(* ========================================================================= *)
(* Basic notions of cardinal arithmetic.                                     *)
(* ========================================================================= *)

needs "Library/wo.ml";;

let TRANS_CHAIN_TAC th =
  MAP_EVERY (fun t -> TRANS_TAC th t THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* We need these a few times, so give them names.                            *)
(* ------------------------------------------------------------------------- *)

let sum_DISTINCT = (Miz3_inline.theorem "@binding:Library/card.ml:14:4:sum_DISTINCT:0" {miz|(!(a :A). (!(a' :B). ~(INL a = INR a'))) [1] by ACCEPT_TAC (distinctness "sum");
|miz});;

let sum_INJECTIVE = (Miz3_inline.theorem "@binding:Library/card.ml:16:4:sum_INJECTIVE:0" {miz|(!a a'. ((INL :A->A+B) a = (INL :A->A+B) a') = a = a') /\
(!a a'. ((INR :B->A+B) a = (INR :B->A+B) a') = a = a') [1] by ACCEPT_TAC (injectivity "sum");
|miz});;

let sum_CASES = (Miz3_inline.theorem "@binding:Library/card.ml:18:4:sum_CASES:0" {miz|(!(x :A+B). (?a. x = INL a) \/ (?a. x = INR a)) [1] by ACCEPT_TAC (prove_cases_thm sum_INDUCT);
|miz});;

let FORALL_SUM_THM = Miz3_inline.prove
 (`(!z. P z) <=> (!x. P(INL x)) /\ (!x. P(INR x))`,
  ("@binding:Library/card.ml:20:4:FORALL_SUM_THM:0", {miz|parameter P be ?151538+?151537->bool;
(forall z. P z) <=> (forall x. P (INL x)) /\ (forall x. P (INR x)) by MESON_TAC [sum_CASES];
|miz}));;

let EXISTS_SUM_THM = Miz3_inline.prove
 (`(?z. P z) <=> (?x. P(INL x)) \/ (?x. P(INR x))`,
  ("@binding:Library/card.ml:24:4:EXISTS_SUM_THM:0", {miz|parameter P be ?151564+?151563->bool;
(exists z. P z) <=> (exists x. P (INL x)) \/ (exists x. P (INR x)) by MESON_TAC [sum_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful lemma to reduce some higher order stuff to first order.            *)
(* ------------------------------------------------------------------------- *)

let FLATTEN_LEMMA = Miz3_inline.prove
 (`(!x. x IN s ==> (g(f(x)) = x)) <=> !y x. x IN s /\ (y = f x) ==> (g y = x)`,
  ("@binding:Library/card.ml:32:4:FLATTEN_LEMMA:0", {miz|parameter s be ?151602->bool;
parameter f be ?151602->?151605;
parameter g be ?151605->?151602;
(forall x. x IN s ==> g (f x) = x) <=>
(forall y x. x IN s /\ y = f x ==> g y = x) by MESON_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Knaster-Tarski fixpoint theorem (used in Schroeder-Bernstein below).      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_SET = Miz3_inline.prove
 (`!f. (!s t. s SUBSET t ==> f(s) SUBSET f(t)) ==> ?s:A->bool. f(s) = s`,
  ("@binding:Library/card.ml:40:4:TARSKI_SET:0", {miz|!(f:(A->bool)->A->bool). ((forall s t. s SUBSET t ==> f s SUBSET f t) ==> (exists s. f s = s))
proof
  let f be (A->bool)->A->bool;
  assume forall s t. s SUBSET t ==> f s SUBSET f t [hyp];
  now [sufficient]
    let a be A->bool;
    let Y be (A->bool)->bool;
    assume {b | f b SUBSET b} = Y [hyp2];
    assume INTERS Y = a [hyp3];
    thus exists s. f s = s
    proof
      forall b. b IN Y <=> f b SUBSET b [fact] by (EXPAND_TAC "Y" THEN REWRITE_TAC [IN_ELIM_THM]), hyp, hyp2, hyp3;
      forall b. b IN Y ==> f a SUBSET b [fact2] by ASM_MESON_TAC [SUBSET_TRANS; IN_INTERS; SUBSET], hyp, hyp2, hyp3, fact;
      f a SUBSET a [sufficient2] by ASM_MESON_TAC [IN_INTERS; SUBSET], hyp, hyp2, hyp3, fact, fact2;
    qed by SUBGOAL_THEN `f(a:A->bool) SUBSET a`
      (fun th -> ASM_MESON_TAC [SUBSET_ANTISYM; IN_INTERS; th]), hyp, hyp2, hyp3, fact, fact2, sufficient2;
  end;
qed by MAP_EVERY ABBREV_TAC
  [`Y = {b:A->bool | f(b) SUBSET b}`;
  `a:A->bool = INTERS Y`], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We need a nonemptiness hypothesis for the nicest total function form.     *)
(* ------------------------------------------------------------------------- *)

let INJECTIVE_LEFT_INVERSE_NONEMPTY = Miz3_inline.prove
 (`(?x. x IN s)
   ==> ((!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) <=>
        ?g. (!y. y IN t ==> g(y) IN s) /\
            (!x. x IN s ==> (g(f(x)) = x)))`,
  ("@binding:Library/card.ml:56:4:INJECTIVE_LEFT_INVERSE_NONEMPTY:0", {miz|parameter t be ?151769->bool;
parameter s be ?151770->bool;
parameter f be ?151770->?151769;
(exists x. x IN s)
==> ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) <=>
     (exists g.
          (forall y. y IN t ==> g y IN s) /\
          (forall x. x IN s ==> g (f x) = x))) by (REWRITE_TAC [FLATTEN_LEMMA; GSYM SKOLEM_THM; AND_FORALL_THM] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now bijectivity.                                                          *)
(* ------------------------------------------------------------------------- *)

let BIJECTIVE_INJECTIVE_SURJECTIVE = Miz3_inline.prove
 (`(!x. x IN s ==> f(x) IN t) /\
   (!y. y IN t ==> ?!x. x IN s /\ (f x = y)) <=>
   (!x. x IN s ==> f(x) IN t) /\
   (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) /\
   (!y. y IN t ==> ?x. x IN s /\ (f x = y))`,
  ("@binding:Library/card.ml:68:4:BIJECTIVE_INJECTIVE_SURJECTIVE:0", {miz|parameter t be ?151874->bool;
parameter s be ?151877->bool;
parameter f be ?151877->?151874;
(forall x. x IN s ==> f x IN t) /\
(forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) <=>
(forall x. x IN s ==> f x IN t) /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
(forall y. y IN t ==> (exists x. x IN s /\ f x = y)) by MESON_TAC [];
|miz}));;

let BIJECTIVE_INVERSES = Miz3_inline.prove
 (`(!x. x IN s ==> f(x) IN t) /\
   (!y. y IN t ==> ?!x. x IN s /\ (f x = y)) <=>
   (!x. x IN s ==> f(x) IN t) /\
   ?g. (!y. y IN t ==> g(y) IN s) /\
       (!y. y IN t ==> (f(g(y)) = y)) /\
       (!x. x IN s ==> (g(f(x)) = x))`,
  ("@binding:Library/card.ml:76:4:BIJECTIVE_INVERSES:0", {miz|parameter t be ?151993->bool;
parameter s be ?151994->bool;
parameter f be ?151994->?151993;
(forall x. x IN s ==> f x IN t) /\
(forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) <=>
(forall x. x IN s ==> f x IN t) /\
(exists g.
     (forall y. y IN t ==> g y IN s) /\
     (forall y. y IN t ==> f (g y) = y) /\
     (forall x. x IN s ==> g (f x) = x))
proof
  (forall x. x IN s ==> f x IN t)
  ==> ((exists g. forall x. x IN s ==> g (f x) = x) /\
       (exists g. forall y. y IN t ==> g y IN s /\ f (g y) = y) <=>
       (exists g.
            (forall y. y IN t ==> g y IN s) /\
            (forall y. y IN t ==> f (g y) = y) /\
            (forall x. x IN s ==> g (f x) = x))) [sufficient2]
  proof
    assume forall x. x IN s ==> f x IN t [hyp];
    now [sufficient5]
      let g be ?151993->?151994;
      thus (exists g. forall x. x IN s ==> g (f x) = x) /\
      (forall y. y IN t ==> g y IN s /\ f (g y) = y) <=>
      (forall y. y IN t ==> g y IN s) /\
      (forall y. y IN t ==> f (g y) = y) /\
      (forall x. x IN s ==> g (f x) = x)
      proof
        (exists g. forall x. x IN s ==> g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> (forall y. y IN t ==> g y IN s) /\
            (forall y. y IN t ==> f (g y) = y) /\
            (forall x. x IN s ==> g (f x) = x) [forward] by ASM_MESON_TAC [], hyp;
        (forall y. y IN t ==> g y IN s) /\
        (forall y. y IN t ==> f (g y) = y) /\
        (forall x. x IN s ==> g (f x) = x)
        ==> (exists g. forall x. x IN s ==> g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) [backward] by ASM_MESON_TAC [], hyp;
      qed by EQ_TAC, forward, backward;
    end;
    (\g.
         (exists g. forall x. x IN s ==> g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)) =
    (\g.
         (forall y. y IN t ==> g y IN s) /\
         (forall y. y IN t ==> f (g y) = y) /\
         (forall x. x IN s ==> g (f x) = x)) [sufficient4] by ABS_TAC, hyp, sufficient5;
    (exists g.
         (exists g. forall x. x IN s ==> g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)) <=>
    (exists g.
         (forall y. y IN t ==> g y IN s) /\
         (forall y. y IN t ==> f (g y) = y) /\
         (forall x. x IN s ==> g (f x) = x)) [sufficient3] by AP_TERM_TAC, sufficient4;
  qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient3;
  (forall x. x IN s ==> f x IN t) /\
  (exists g. forall x. x IN s ==> g (f x) = x) /\
  (exists g. forall y. y IN t ==> g y IN s /\ f (g y) = y) <=>
  (forall x. x IN s ==> f x IN t) /\
  (exists g.
       (forall y. y IN t ==> g y IN s) /\
       (forall y. y IN t ==> f (g y) = y) /\
       (forall x. x IN s ==> g (f x) = x)) [sufficient] by MATCH_MP_TAC
    (TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`), sufficient2;
qed by REWRITE_TAC
  [BIJECTIVE_INJECTIVE_SURJECTIVE;
  INJECTIVE_ON_LEFT_INVERSE;
  SURJECTIVE_ON_RIGHT_INVERSE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other variants of cardinal equality.                                      *)
(* ------------------------------------------------------------------------- *)

let EQ_C_BIJECTIONS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s =_c t <=> ?f g. (!x. x IN s ==> f x IN t /\ g(f x) = x) /\
                          (!y. y IN t ==> g y IN s /\ f(g y) = y)`,
  ("@binding:Library/card.ml:94:4:EQ_C_BIJECTIONS:0", {miz|!(s:A->bool) (t:B->bool). (s =_c t <=>
(exists f g.
     (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
     (forall y. y IN t ==> g y IN s /\ f (g y) = y)))
proof
  let s be A->bool;
  let t be B->bool;
  now [sufficient4]
    let f be A->B;
    thus (\f.
         (forall x. x IN s ==> f x IN t) /\
         (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
    f <=>
    (\f.
         exists g.
             (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
             (forall y. y IN t ==> g y IN s /\ f (g y) = y))
    f
    proof
      now [forward]
        assume (forall x. x IN s ==> f x IN t) /\
        (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) [hyp];
        thus exists g.
            (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y)
        proof
          take \y. @x. x IN s /\ f x = y;
        qed by ASM_MESON_TAC [], hyp;
      end;
      (exists g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y))
      ==> (forall x. x IN s ==> f x IN t) /\
          (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) [backward] by MESON_TAC [];
      (forall x. x IN s ==> f x IN t) /\
      (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) <=>
      (exists g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient5] by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [], sufficient5;
  end;
  forall x.
      (\f.
           (forall x. x IN s ==> f x IN t) /\
           (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
      x <=>
      (\f.
           exists g.
               (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
               (forall y. y IN t ==> g y IN s /\ f (g y) = y))
      x [sufficient3] by X_GEN_TAC `f:A->B`, sufficient4;
  (\f.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))) =
  (\f.
       exists g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient2] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient3;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))) <=>
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let EQ_C = Miz3_inline.prove
 (`s =_c t <=>
   ?R:A#B->bool. (!x y. R(x,y) ==> x IN s /\ y IN t) /\
                 (!x. x IN s ==> ?!y. y IN t /\ R(x,y)) /\
                 (!y. y IN t ==> ?!x. x IN s /\ R(x,y))`,
  ("@binding:Library/card.ml:105:4:EQ_C:0", {miz|parameter t be B->bool;
parameter s be A->bool;
s =_c t <=>
(exists R.
     (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
     (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
     (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))))
proof
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
  ==> (exists R.
           (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
           (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
           (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) [forward]
  proof
    now [sufficient2]
      let f be A->B;
      assume forall x. x IN s ==> f x IN t [hyp];
      assume forall y. y IN t ==> (existsunique x. x IN s /\ f x = y) [hyp2];
      thus exists R.
          (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
          (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
          (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))
      proof
        (forall x y.
             (\(x,y). x IN s /\ y IN t /\ y = f x) (x,y) ==> x IN s /\ y IN t) /\
        (forall x.
             x IN s
             ==> (existsunique y.
                      y IN t /\ (\(x,y). x IN s /\ y IN t /\ y = f x) (x,y))) /\
        (forall y.
             y IN t
             ==> (existsunique x.
                      x IN s /\ (\(x,y). x IN s /\ y IN t /\ y = f x) (x,y))) [sufficient3] by (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by EXISTS_TAC `\(x:A,y:B). x IN s /\ y IN t /\ (y = f x)`, hyp, hyp2, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), sufficient2;
  (exists R.
       (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))))
  ==> (exists f.
           (forall x. x IN s ==> f x IN t) /\
           (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))) [backward]
  proof
    now [sufficient4]
      let R be A#B->bool;
      assume forall x y. R (x,y) ==> x IN s /\ y IN t [hyp3];
      thus (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
      (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))
      ==> (exists f.
               (forall x. x IN s ==> f x IN t) /\
               (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
      proof
        now [sufficient5]
          assume forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)) [hyp4];
          thus (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y)))
          ==> (exists f.
                   (forall x. x IN s ==> f x IN t) /\
                   (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
          proof
            forall y.
                (forall x.
                     x IN s ==> (forall y'. y' IN t /\ R (x,y') <=> y x = y'))
                ==> (forall x. x IN s ==> y x IN t) /\
                    (forall y'. y' IN t ==> (existsunique x. x IN s /\ y x = y')) [sufficient7] by ASM_MESON_TAC [], hyp3, hyp4;
            (exists y.
                 forall x. x IN s ==> (forall y'. y' IN t /\ R (x,y') <=> y x = y'))
            ==> (exists f.
                     (forall x. x IN s ==> f x IN t) /\
                     (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))) [sufficient6] by MATCH_MP_TAC MONO_EXISTS, sufficient7;
          qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
            [EXISTS_UNIQUE_ALT; RIGHT_IMP_EXISTS_THM; SKOLEM_THM], hyp3, hyp4, sufficient6;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp3, sufficient5;
    end;
  qed by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient4;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))) <=>
  (exists R.
       (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let EQ_C_ALT = Miz3_inline.prove
 (`s =_c t <=>
   ?R:A#B->bool. (!x. x IN s ==> ?!y. y IN t /\ R(x,y)) /\
                 (!y. y IN t ==> ?!x. x IN s /\ R(x,y))`,
  ("@binding:Library/card.ml:120:4:EQ_C_ALT:0", {miz|parameter t be B->bool;
parameter s be A->bool;
s =_c t <=>
(exists R.
     (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
     (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))))
proof
  (exists R.
       (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))))
  ==> (exists R.
           (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
           (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) [forward]
  proof
    forall R.
        (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
        (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
        (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))
        ==> (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
            (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))) [sufficient2] by SIMP_TAC [];
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient2;
  (exists R.
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y))))
  ==> (exists R.
           (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
           (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
           (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) [backward]
  proof
    now [sufficient3]
      let R be A#B->bool;
      assume forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y)) [hyp];
      assume forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)) [hyp2];
      thus exists R.
          (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
          (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
          (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))
      proof
        (forall x y.
             (\(x,y). R (x,y) /\ x IN s /\ y IN t) (x,y) ==> x IN s /\ y IN t) /\
        (forall x.
             x IN s
             ==> (existsunique y.
                      y IN t /\ (\(x,y). R (x,y) /\ x IN s /\ y IN t) (x,y))) /\
        (forall y.
             y IN t
             ==> (existsunique x.
                      x IN s /\ (\(x,y). R (x,y) /\ x IN s /\ y IN t) (x,y))) [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by EXISTS_TAC `\(x,y). (R:A#B->bool)(x,y) /\ x IN s /\ y IN t`, hyp, hyp2, sufficient4;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `R:A#B->bool` STRIP_ASSUME_TAC), sufficient3;
  (exists R.
       (forall x y. R (x,y) ==> x IN s /\ y IN t) /\
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) <=>
  (exists R.
       (forall x. x IN s ==> (existsunique y. y IN t /\ R (x,y))) /\
       (forall y. y IN t ==> (existsunique x. x IN s /\ R (x,y)))) [sufficient] by EQ_TAC, forward, backward;
qed by GEN_REWRITE_TAC LAND_CONV [EQ_C], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The "easy" ordering properties.                                           *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_REFL = Miz3_inline.prove
 (`!s:A->bool. s <=_c s`,
  ("@binding:Library/card.ml:134:4:CARD_LE_REFL:0", {miz|!(s:A->bool). (s <=_c s)
proof
  let s be A->bool;
  exists f.
      (forall x. x IN s ==> f x IN s) /\
      (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient]
  proof
    take (\(x :A). x);
  qed by SIMP_TAC [];
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_EMPTY_LE = Miz3_inline.prove
 (`!s:B->bool. ({}:A->bool) <=_c s`,
  ("@binding:Library/card.ml:138:4:CARD_EMPTY_LE:0", {miz|!(s:B->bool). (({} :A->bool) <=_c s) by REWRITE_TAC [LE_C; NOT_IN_EMPTY];
|miz}));;

let CARD_LE_TRANS = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
       s <=_c t /\ t <=_c u ==> s <=_c u`,
  ("@binding:Library/card.ml:142:4:CARD_LE_TRANS:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s <=_c t /\ t <=_c u ==> s <=_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
  (exists f.
       (forall x. x IN t ==> f x IN u) /\
       (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
  ==> (exists f.
           (forall x. x IN s ==> f x IN u) /\
           (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) [sufficient]
  proof
    assume (exists f.
         (forall x. x IN s ==> f x IN t) /\
         (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
    (exists f.
         (forall x. x IN t ==> f x IN u) /\
         (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y)) [given];
    consider f such that (forall x. x IN s ==> f x IN t) /\
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [given_fact] by MESON_TAC, given;
    consider g such that (forall x. x IN t ==> g x IN u) /\
    (forall x y. x IN t /\ y IN t /\ g x = g y ==> x = y) [given_fact2] by MESON_TAC, given;
    (forall x. x IN s ==> (g o f) x IN u) /\
    (forall x y. x IN s /\ y IN s /\ (g o f) x = (g o f) y ==> x = y) [sufficient2] by (REWRITE_TAC [o_THM] THEN ASM_MESON_TAC []), given_fact, given_fact2;
  qed by EXISTS_TAC `(g:B->C) o (f:A->B)`, given_fact, given_fact2, sufficient2;
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_LT_REFL = Miz3_inline.prove
 (`!s:A->bool. ~(s <_c s)`,
  ("@binding:Library/card.ml:151:4:CARD_LT_REFL:0", {miz|!(s:A->bool). (~(s <_c s)) by MESON_TAC [lt_c; CARD_LE_REFL];
|miz}));;

let CARD_LET_TRANS = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
       s <=_c t /\ t <_c u ==> s <_c u`,
  ("@binding:Library/card.ml:155:4:CARD_LET_TRANS:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s <=_c t /\ t <_c u ==> s <_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  (s <=_c t /\ t <=_c u ==> s <=_c u) /\
  (u <=_c s /\ s <=_c t ==> u <=_c t) [sufficient2] by REWRITE_TAC [CARD_LE_TRANS];
  s <=_c t /\ t <=_c u /\ ~(u <=_c t) ==> s <=_c u /\ ~(u <=_c s) [sufficient] by MATCH_MP_TAC
    (TAUT
       `(a /\ b ==> c) /\ (c' /\ a ==> b')
                       ==> a /\ b /\ ~b' ==> c /\ ~c'`), sufficient2;
qed by REWRITE_TAC [lt_c], sufficient;
|miz}));;

let CARD_LTE_TRANS = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
       s <_c t /\ t <=_c u ==> s <_c u`,
  ("@binding:Library/card.ml:163:4:CARD_LTE_TRANS:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s <_c t /\ t <=_c u ==> s <_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  (s <=_c t /\ t <=_c u ==> s <=_c u) /\
  (t <=_c u /\ u <=_c s ==> t <=_c s) [sufficient2] by REWRITE_TAC [CARD_LE_TRANS];
  (s <=_c t /\ ~(t <=_c s)) /\ t <=_c u ==> s <=_c u /\ ~(u <=_c s) [sufficient] by MATCH_MP_TAC
    (TAUT
       `(a /\ b ==> c) /\ (b /\ c' ==> a')
                       ==> (a /\ ~a') /\ b ==> c /\ ~c'`), sufficient2;
qed by REWRITE_TAC [lt_c], sufficient;
|miz}));;

let CARD_LT_TRANS = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
       s <_c t /\ t <_c u ==> s <_c u`,
  ("@binding:Library/card.ml:171:4:CARD_LT_TRANS:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s <_c t /\ t <_c u ==> s <_c u) by MESON_TAC [lt_c; CARD_LTE_TRANS];
|miz}));;

let CARD_EQ_REFL = Miz3_inline.prove
 (`!s:A->bool. s =_c s`,
  ("@binding:Library/card.ml:176:4:CARD_EQ_REFL:0", {miz|!(s:A->bool). (s =_c s)
proof
  let s be A->bool;
  exists f.
      (forall x. x IN s ==> f x IN s) /\
      (forall y. y IN s ==> (existsunique x. x IN s /\ f x = y)) [sufficient]
  proof
    take (\(x :A). x);
  qed by (SIMP_TAC [] THEN MESON_TAC []);
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let CARD_EQ_REFL_IMP = Miz3_inline.prove
 (`!s t:A->bool. s = t ==> s =_c t`,
  ("@binding:Library/card.ml:181:4:CARD_EQ_REFL_IMP:0", {miz|!(s:A->bool) t. (s = t ==> s =_c t) by SIMP_TAC [CARD_EQ_REFL];
|miz}));;

let CARD_EQ_SYM = Miz3_inline.prove
 (`!s t. s =_c t <=> t =_c s`,
  ("@binding:Library/card.ml:185:4:CARD_EQ_SYM:0", {miz|!(s:?152510->bool) (t:?152511->bool). (s =_c t <=> t =_c s)
proof
  let s be ?152510->bool;
  let t be ?152511->bool;
  now [sufficient4]
    let f be ?152510->?152511;
    let g be ?152511->?152510;
    thus (forall x. x IN s ==> f x IN t) /\
    (forall y. y IN t ==> g y IN s) /\
    (forall y. y IN t ==> f (g y) = y) /\
    (forall x. x IN s ==> g (f x) = x) <=>
    (forall x. x IN t ==> g x IN s) /\
    (forall y. y IN s ==> f y IN t) /\
    (forall y. y IN s ==> g (f y) = y) /\
    (forall x. x IN t ==> f (g x) = x) by REWRITE_TAC [CONJ_ACI];
  end;
  (exists f g.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> g y IN s) /\
       (forall y. y IN t ==> f (g y) = y) /\
       (forall x. x IN s ==> g (f x) = x)) <=>
  (exists g f.
       (forall x. x IN t ==> f x IN s) /\
       (forall y. y IN s ==> g y IN t) /\
       (forall y. y IN s ==> f (g y) = y) /\
       (forall x. x IN t ==> g (f x) = x)) [sufficient3] by REPEAT (then_ AP_TERM_TAC ABS_TAC), sufficient4;
  (exists f g.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> g y IN s) /\
       (forall y. y IN t ==> f (g y) = y) /\
       (forall x. x IN s ==> g (f x) = x)) <=>
  (exists f g.
       (forall x. x IN t ==> f x IN s) /\
       (forall y. y IN s ==> g y IN t) /\
       (forall y. y IN s ==> f (g y) = y) /\
       (forall x. x IN t ==> g (f x) = x)) [sufficient2] by GEN_REWRITE_TAC RAND_CONV [SWAP_EXISTS_THM], sufficient3;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (exists g.
            (forall y. y IN t ==> g y IN s) /\
            (forall y. y IN t ==> f (g y) = y) /\
            (forall x. x IN s ==> g (f x) = x))) <=>
  (exists f.
       (forall x. x IN t ==> f x IN s) /\
       (exists g.
            (forall y. y IN s ==> g y IN t) /\
            (forall y. y IN s ==> f (g y) = y) /\
            (forall x. x IN t ==> g (f x) = x))) [sufficient] by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [eq_c; BIJECTIVE_INVERSES], sufficient;
|miz}));;

let CARD_EQ_IMP_LE = Miz3_inline.prove
 (`!s t. s =_c t ==> s <=_c t`,
  ("@binding:Library/card.ml:192:4:CARD_EQ_IMP_LE:0", {miz|!(s:?152529->bool) (t:?152530->bool). (s =_c t ==> s <=_c t) by (REWRITE_TAC [le_c; eq_c] THEN MESON_TAC []);
|miz}));;

let CARD_LT_IMP_LE = Miz3_inline.prove
 (`!s t. s <_c t ==> s <=_c t`,
  ("@binding:Library/card.ml:196:4:CARD_LT_IMP_LE:0", {miz|!(s:?152548->bool) (t:?152549->bool). (s <_c t ==> s <=_c t) by SIMP_TAC [lt_c];
|miz}));;

let CARD_LE_RELATIONAL = Miz3_inline.prove
 (`!R:A->B->bool.
        (!x y y'. x IN s /\ R x y /\ R x y' ==> y = y')
        ==> {y | ?x. x IN s /\ R x y} <=_c s`,
  ("@binding:Library/card.ml:200:4:CARD_LE_RELATIONAL:0", {miz|parameter s be A->bool;
!(R:A->B->bool). ((forall x y y'. x IN s /\ R x y /\ R x y' ==> y = y')
==> {y | exists x. x IN s /\ R x y} <=_c s)
proof
  let R be A->B->bool;
  assume forall x y y'. x IN s /\ R x y /\ R x y' ==> y = y' [hyp];
  exists f.
      (forall x. x IN {y | exists x. x IN s /\ R x y} ==> f x IN s) /\
      (forall x y.
           x IN {y | exists x. x IN s /\ R x y} /\
           y IN {y | exists x. x IN s /\ R x y} /\
           f x = f y
           ==> x = y) [sufficient]
  proof
    take \y. @x. x IN s /\ R x y;
  qed by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_LE_RELATIONAL_FULL = Miz3_inline.prove
 (`!R:A->B->bool s t.
        (!y. y IN t ==> ?x. x IN s /\ R x y) /\
        (!x y y'. x IN s /\ y IN t /\ y' IN t /\ R x y /\ R x y' ==> y = y')
        ==> t <=_c s`,
  ("@binding:Library/card.ml:208:4:CARD_LE_RELATIONAL_FULL:0", {miz|!(R:A->B->bool) s t. ((forall y. y IN t ==> (exists x. x IN s /\ R x y)) /\
(forall x y y'.
     x IN s /\ y IN t /\ y' IN t /\ R x y /\ R x y' ==> y = y')
==> t <=_c s)
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  assume (forall y. y IN t ==> (exists x. x IN s /\ R x y)) /\
  (forall x y y'.
       x IN s /\ y IN t /\ y' IN t /\ R x y /\ R x y' ==> y = y') [hyp];
  exists f.
      (forall x. x IN t ==> f x IN s) /\
      (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y) [sufficient]
  proof
    take \y. @x. x IN s /\ R x y;
  qed by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_LE_EMPTY = Miz3_inline.prove
 (`!s. s <=_c {} <=> s = {}`,
  ("@binding:Library/card.ml:217:4:CARD_LE_EMPTY:0", {miz|!(s:?152738->bool). (s <=_c ({} :?152734->bool) <=> s = {}) by (REWRITE_TAC [le_c; EXTENSION; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let CARD_EQ_EMPTY = Miz3_inline.prove
 (`!s. s =_c {} <=> s = {}`,
  ("@binding:Library/card.ml:221:4:CARD_EQ_EMPTY:0", {miz|!(s:?152754->bool). (s =_c ({} :?152750->bool) <=> s = {}) by REWRITE_TAC [eq_c; EXTENSION; NOT_IN_EMPTY];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Antisymmetry (the Schroeder-Bernstein theorem).                           *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_ANTISYM = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t /\ t <=_c s <=> (s =_c t)`,
  ("@binding:Library/card.ml:229:4:CARD_LE_ANTISYM:0", {miz|(!(s :A->bool). (!(t :B->bool). (s <=_c t /\ t <=_c s) = (s =_c t))) [1]
proof
  let s be A->bool;
  let t be B->bool;
  !g f.
      (!x y. x IN t /\ y IN t ==> (g x = g y) = x = y)
      ==> (!x. x IN t ==> g x IN s)
      ==> (!x y. x IN s /\ y IN s ==> (f x = f y) = x = y)
      ==> (!x. x IN s ==> f x IN t)
      ==> (?R.
               (!x y. R (x,y) ==> x IN s /\ y IN t) /\
               (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
               (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [2]
  proof
    let g be B->A;
    let f be A->B;
    assume !x y. x IN t /\ y IN t ==> (g x = g y) = x = y [3];
    assume !x. x IN t ==> g x IN s [4];
    assume !x y. x IN s /\ y IN s ==> (f x = f y) = x = y [5];
    assume !x. x IN s ==> f x IN t [6];
    !s' t'.
    s' SUBSET t'
    ==> IMAGE g (t DIFF IMAGE f (s DIFF s')) SUBSET
    IMAGE g (t DIFF IMAGE f (s DIFF t')) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),6,5,4,3;
    !u.
    IMAGE g (t DIFF IMAGE f (s DIFF u)) = u
    ==> (?R.
       (!x y. R (x,y) ==> x IN s /\ y IN t) /\
       (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
       (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [8]
    proof
      let u be A->bool;
      assume IMAGE g (t DIFF IMAGE f (s DIFF u)) = u [9];
      !y.
          y IN t
          ==> (?!x.
                   x IN s /\
                   x IN s /\
                   y IN t /\
                   (~(x IN u) /\ y = f x \/ x IN u /\ x = g y)) [10]
      proof
        let y be B;
        y IN t
        ==> (?!x.
                 x IN s /\
                 x IN s /\
                 y IN t /\
                 (~(x IN u) /\ y = f x \/ x IN u /\ x = g y)) [11]
        proof
          assume y IN t [12];
          y IN IMAGE f (s DIFF u)
          ==> (?!x.
                   x IN s /\
                   x IN s /\
                   y IN t /\
                   (~(x IN u) /\ y = f x \/ x IN u /\ x = g y)) [13]
          proof
            assume y IN IMAGE f (s DIFF u) [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,9,12,14;
          ~(y IN IMAGE f (s DIFF u))
          ==> (?!x.
                   x IN s /\
                   x IN s /\
                   y IN t /\
                   (~(x IN u) /\ y = f x \/ x IN u /\ x = g y)) [15]
          proof
            assume ~(y IN IMAGE f (s DIFF u)) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,9,12,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y IN IMAGE (f:A->B) (s DIFF u)")),6,5,4,3,9,12,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,11;
      (!x y.
           x IN s /\
           y IN t /\
           (~(x IN u) /\ y = f x \/ x IN u /\ x = g y)
           ==> x IN s /\ y IN t) /\
      (!x.
           x IN s
           ==> (?!y.
                    y IN t /\
                    x IN s /\
                    y IN t /\
                    (~(x IN u) /\ y = f x \/ x IN u /\ x = g y))) /\
      (!y.
           y IN t
           ==> (?!x.
                    x IN s /\
                    x IN s /\
                    y IN t /\
                    (~(x IN u) /\ y = f x \/ x IN u /\ x = g y))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])),6,5,4,3,9,10;
      (!x y.
           (\(x,y).
                x IN s /\
                y IN t /\
                (~(x IN u) /\ y = f x \/ x IN u /\ x = g y))
           (x,y)
           ==> x IN s /\ y IN t) /\
      (!x.
           x IN s
           ==> (?!y.
                    y IN t /\
                    (\(x,y).
                         x IN s /\
                         y IN t /\
                         (~(x IN u) /\ y = f x \/ x IN u /\ x = g y))
                    (x,y))) /\
      (!y.
           y IN t
           ==> (?!x.
                    x IN s /\
                    (\(x,y).
                         x IN s /\
                         y IN t /\
                         (~(x IN u) /\ y = f x \/ x IN u /\ x = g y))
                    (x,y))) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,5,4,3,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\(x:A,y:B). x IN s /\\ y IN t /\\\n                          (~(x IN u) /\\ y = f x \\/ x IN u /\\ x = g y)")),6,5,4,3,9,18;
    (?s'. IMAGE g (t DIFF IMAGE f (s DIFF s')) = s')
    ==> (?R.
    (!x y. R (x,y) ==> x IN s /\ y IN t) /\
    (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
    (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "u:A->bool"))),6,5,4,3,8;
    ((!s' t'.
    s' SUBSET t'
    ==> IMAGE g (t DIFF IMAGE f (s DIFF s')) SUBSET
    IMAGE g (t DIFF IMAGE f (s DIFF t')))
    ==> (?s'. IMAGE g (t DIFF IMAGE f (s DIFF s')) = s'))
    ==> (?R.
    (!x y. R (x,y) ==> x IN s /\ y IN t) /\
    (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
    (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,7,19;
    ((!s' t'.
    s' SUBSET t'
    ==> (\X. IMAGE g (t DIFF IMAGE f (s DIFF X))) s' SUBSET
    (\X. IMAGE g (t DIFF IMAGE f (s DIFF X))) t')
    ==> (?s'. (\X. IMAGE g (t DIFF IMAGE f (s DIFF X))) s' = s'))
    ==> (?R.
    (!x y. R (x,y) ==> x IN s /\ y IN t) /\
    (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
    (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,3,20;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPEC
     (parse_term "\\X. IMAGE (g:B->A) (t DIFF IMAGE (f:A->B) (s DIFF X))")
     TARSKI_SET)),6,5,4,3,21;
  (?f.
       (!x. x IN s ==> f x IN t) /\
       (!x y. x IN s /\ y IN s ==> (f x = f y) = x = y)) /\
  (?f.
       (!x. x IN t ==> f x IN s) /\
       (!x y. x IN t /\ y IN t ==> (f x = f y) = x = y))
  ==> (?R.
           (!x y. R (x,y) ==> x IN s /\ y IN t) /\
           (!x. x IN s ==> (?!y. y IN t /\ R (x,y))) /\
           (!y. y IN t ==> (?!x. x IN s /\ R (x,y)))) [22] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "f:A->B") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "g:B->A") STRIP_ASSUME_TAC))),2;
  s <=_c t /\ t <=_c s ==> s =_c t [23]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; EQ_C; INJECTIVE_ON_ALT]),22;
  s =_c t ==> s <=_c t /\ t <=_c s [24]
    from MESON_TAC [CARD_EQ_IMP_LE; CARD_EQ_SYM];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),23,24;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Totality (cardinal comparability).                                        *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_TOTAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t \/ t <=_c s`,
  ("@binding:Library/card.ml:250:4:CARD_LE_TOTAL:0", {miz|(!(s :A->bool). (!(t :B->bool). s <=_c t \/ t <=_c s)) [1]
proof
  (!(t :B->bool). (!(s :A->bool). s <=_c t \/ t <=_c s)) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    !P.
    (\R.
    (!x y. R (x,y) ==> x IN s /\ y IN t) /\
    (!x y y'. R (x,y) /\ R (x,y') ==> y = y') /\
    (!x x' y. R (x,y) /\ R (x',y) ==> x = x')) =
    P
    ==> s <=_c t \/ t <=_c s [3]
    proof
      let P be (A#B->bool)->bool;
      assume (\R.
                  (!x y. R (x,y) ==> x IN s /\ y IN t) /\
                  (!x y y'. R (x,y) /\ R (x,y') ==> y = y') /\
                  (!x x' y. R (x,y) /\ R (x',y) ==> x = x')) =
             P [4];
      !c.
          (!x. x IN c ==> P x) /\
          (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
          ==> P (UNIONS c) [5]
      proof
        let c be (A#B->bool)->bool;
        (!x.
             c x
             ==> (!x' y. x (x',y) ==> s x' /\ t y) /\
                 (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                 (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
        (!x y.
             c x /\ c y
             ==> (!x'. x x' ==> y x') \/ (!x'. y x' ==> x x'))
        ==> (!x y. (?u. c u /\ u (x,y)) ==> s x /\ t y) /\
            (!x y y'.
                 (?u. c u /\ u (x,y)) /\ (?u. c u /\ u (x,y'))
                 ==> y = y') /\
            (!x x' y.
                 (?u. c u /\ u (x,y)) /\ (?u. c u /\ u (x',y))
                 ==> x = x') [6]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
        (!x.
             x IN c
             ==> (!x' y. x (x',y) ==> x' IN s /\ y IN t) /\
                 (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                 (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
        (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
        ==> (!x y. (?u. u IN c /\ x,y IN u) ==> x IN s /\ y IN t) /\
            (!x y y'.
                 (?u. u IN c /\ x,y IN u) /\ (?u. u IN c /\ x,y' IN u)
                 ==> y = y') /\
            (!x x' y.
                 (?u. u IN c /\ x,y IN u) /\ (?u. u IN c /\ x',y IN u)
                 ==> x = x') [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN]),4,6;
        (!x.
             x IN c
             ==> (!x' y. x (x',y) ==> x' IN s /\ y IN t) /\
                 (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                 (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
        (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
        ==> (!x y. UNIONS c (x,y) ==> x IN s /\ y IN t) /\
            (!x y y'. UNIONS c (x,y) /\ UNIONS c (x,y') ==> y = y') /\
            (!x x' y. UNIONS c (x,y) /\ UNIONS c (x',y) ==> x = x') [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS; IN_ELIM_THM]),4,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (EXPAND_TAC "P"),4,8;
      !R.
          (!x.
               ((!x' y. x (x',y) ==> x' IN s /\ y IN t) /\
                (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
               R SUBSET x
               ==> R = x)
          ==> (!x x' y. R (x,y) /\ R (x',y) ==> x = x')
          ==> (!x y y'. R (x,y) /\ R (x,y') ==> y = y')
          ==> (!x y. R (x,y) ==> x IN s /\ y IN t)
          ==> s <=_c t \/ t <=_c s [9]
      proof
        let R be A#B->bool;
        assume !x.
                   ((!x' y. x (x',y) ==> x' IN s /\ y IN t) /\
                    (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                    (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
                   R SUBSET x
                   ==> R = x [10];
        assume !x x' y. R (x,y) /\ R (x',y) ==> x = x' [11];
        assume !x y y'. R (x,y) /\ R (x,y') ==> y = y' [12];
        assume !x y. R (x,y) ==> x IN s /\ y IN t [13];
        (!x. x IN s ==> (?y. y IN t /\ R (x,y))) \/
        (!y. y IN t ==> (?x. x IN s /\ R (x,y)))
        ==> s <=_c t \/ t <=_c s [14]
        proof
          assume (!x. x IN s ==> (?y. y IN t /\ R (x,y))) \/
                 (!y. y IN t ==> (?x. x IN s /\ R (x,y))) [15];
          (?y. !x. x IN s ==> y x IN t /\ R (x,y x))
          ==> (?f.
                   (!x. x IN s ==> f x IN t) /\
                   (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) \/
              (?f.
                   (!x. x IN t ==> f x IN s) /\
                   (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),13,12,11;
          (!x. x IN s ==> (?y. y IN t /\ R (x,y)))
          ==> s <=_c t \/ t <=_c s [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM; le_c]),13,12,11,16;
          (?x. !y. y IN t ==> x y IN s /\ R (x y,y))
          ==> (?f.
                   (!x. x IN s ==> f x IN t) /\
                   (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) \/
              (?f.
                   (!x. x IN t ==> f x IN s) /\
                   (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),13,12,11;
          (!y. y IN t ==> (?x. x IN s /\ R (x,y)))
          ==> s <=_c t \/ t <=_c s [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM; le_c]),13,12,11,18;
          s <=_c t \/ t <=_c s [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN MP_TAC)),13,12,11,15,17,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) (K ALL_TAC) (SPEC (parse_term "\\(x:A,y:B). T")))),13,12,11,10,15,20;
        ~((!x. x IN s ==> (?y. y IN t /\ R (x,y))) \/
          (!y. y IN t ==> (?x. x IN s /\ R (x,y))))
        ==> s <=_c t \/ t <=_c s [21]
        proof
          assume ~((!x. x IN s ==> (?y. y IN t /\ R (x,y))) \/
                   (!y. y IN t ==> (?x. x IN s /\ R (x,y)))) [22];
          !b a.
              b IN t /\ ~(?x. x IN s /\ R (x,b))
              ==> a IN s /\ ~(?y. y IN t /\ R (a,y))
              ==> s <=_c t \/ t <=_c s [23]
          proof
            let b be B;
            let a be A;
            assume b IN t /\ ~(?x. x IN s /\ R (x,b)) [24];
            assume a IN s /\ ~(?y. y IN t /\ R (a,y)) [25];
            t b /\ ~(?x. s x /\ R (x,b))
            ==> s a /\ ~(?y. t y /\ R (a,y))
            ==> (!x x' y. R (x,y) /\ R (x',y) ==> x = x')
            ==> (!x y y'. R (x,y) /\ R (x,y') ==> y = y')
            ==> (!x y. R (x,y) ==> s x /\ t y)
            ==> (((!x y. x = a /\ y = b \/ R (x,y) ==> s x /\ t y) /\
                  (!x y y'.
                       (x = a /\ y = b \/ R (x,y)) /\
                       (x = a /\ y' = b \/ R (x,y'))
                       ==> y = y') /\
                  (!x x' y.
                       (x = a /\ y = b \/ R (x,y)) /\
                       (x' = a /\ y = b \/ R (x',y))
                       ==> x = x')) /\
                 (!p1 p2. R (p1,p2) ==> p1 = a /\ p2 = b \/ R (p1,p2))
                 ==> (!p1 p2.
                          R (p1,p2) = (p1 = a /\ p2 = b \/ R (p1,p2))))
            ==> s <=_c t \/ t <=_c s [26]
            proof
              assume t b /\ ~(?x. s x /\ R (x,b)) [27];
              assume s a /\ ~(?y. t y /\ R (a,y)) [28];
              assume !x x' y. R (x,y) /\ R (x',y) ==> x = x' [29];
              assume !x y y'. R (x,y) /\ R (x,y') ==> y = y' [30];
              assume !x y. R (x,y) ==> s x /\ t y [31];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),31,30,29,28,27;
            (((!x y. x = a /\ y = b \/ R (x,y) ==> s x /\ t y) /\
              (!x y y'.
                   (x = a /\ y = b \/ R (x,y)) /\
                   (x = a /\ y' = b \/ R (x,y'))
                   ==> y = y') /\
              (!x x' y.
                   (x = a /\ y = b \/ R (x,y)) /\
                   (x' = a /\ y = b \/ R (x',y))
                   ==> x = x')) /\
             (!p1 p2. R (p1,p2) ==> p1 = a /\ p2 = b \/ R (p1,p2))
             ==> (!p1 p2. R (p1,p2) = (p1 = a /\ p2 = b \/ R (p1,p2))))
            ==> s <=_c t \/ t <=_c s [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),13,12,11,25,24,26;
            (((!x y.
                   (\(x,y). x = a /\ y = b \/ R (x,y)) (x,y)
                   ==> x IN s /\ y IN t) /\
              (!x y y'.
                   (\(x,y). x = a /\ y = b \/ R (x,y)) (x,y) /\
                   (\(x,y). x = a /\ y = b \/ R (x,y)) (x,y')
                   ==> y = y') /\
              (!x x' y.
                   (\(x,y). x = a /\ y = b \/ R (x,y)) (x,y) /\
                   (\(x,y). x = a /\ y = b \/ R (x,y)) (x',y)
                   ==> x = x')) /\
             R SUBSET (\(x,y). x = a /\ y = b \/ R (x,y))
             ==> R = (\(x,y). x = a /\ y = b \/ R (x,y)))
            ==> s <=_c t \/ t <=_c s [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN; EXTENSION]),13,12,11,25,24,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC (parse_term "\\(x:A,y:B). (x = a) /\\ (y = b) \\/ R(x,y)")))),13,12,11,10,25,24,33;
          (?x. x IN s /\ ~(?y. y IN t /\ R (x,y))) /\
          (?y. y IN t /\ ~(?x. x IN s /\ R (x,y)))
          ==> s <=_c t \/ t <=_c s [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:A"))
     (X_CHOOSE_TAC (parse_term "b:B")))),13,12,11,10,23;
          ~(!x. x IN s ==> (?y. y IN t /\ R (x,y))) /\
          ~(!y. y IN t ==> (?x. x IN s /\ R (x,y)))
          ==> s <=_c t \/ t <=_c s [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),13,12,11,10,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [DE_MORGAN_THM]))),13,12,11,10,22,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(!x:A. x IN s ==> ?y:B. y IN t /\\ R(x,y)) \\/\n                 (!y:B. y IN t ==> ?x:A. x IN s /\\ R(x,y))")),13,12,11,10,14,21;
      (?a.
           ((!x y. a (x,y) ==> x IN s /\ y IN t) /\
            (!x y y'. a (x,y) /\ a (x,y') ==> y = y') /\
            (!x x' y. a (x,y) /\ a (x',y) ==> x = x')) /\
           (!x.
                ((!x' y. x (x',y) ==> x' IN s /\ y IN t) /\
                 (!x' y y'. x (x',y) /\ x (x',y') ==> y = y') /\
                 (!x' x'' y. x (x',y) /\ x (x'',y) ==> x' = x'')) /\
                a SUBSET x
                ==> a = x))
      ==> s <=_c t \/ t <=_c s [36]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "R:A#B->bool") STRIP_ASSUME_TAC)),9;
      (?a.
           (\R.
                (!x y. R (x,y) ==> x IN s /\ y IN t) /\
                (!x y y'. R (x,y) /\ R (x,y') ==> y = y') /\
                (!x x' y. R (x,y) /\ R (x',y) ==> x = x'))
           a /\
           (!x.
                (\R.
                     (!x y. R (x,y) ==> x IN s /\ y IN t) /\
                     (!x y y'. R (x,y) /\ R (x,y') ==> y = y') /\
                     (!x x' y. R (x,y) /\ R (x',y) ==> x = x'))
                x /\
                a SUBSET x
                ==> a = x))
      ==> s <=_c t \/ t <=_c s [37]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),36;
      (?a. P a /\ (!x. P x /\ a SUBSET x ==> a = x))
      ==> s <=_c t \/ t <=_c s [38]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),4,37;
      ((!c.
            (!x. x IN c ==> P x) /\
            (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
            ==> P (UNIONS c))
       ==> (?a. P a /\ (!x. P x /\ a SUBSET x ==> a = x)))
      ==> s <=_c t \/ t <=_c s [39]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),4,5,38;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "P:((A#B)->bool)->bool") ZL_SUBSETS_UNIONS)),4,39;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC
  (parse_term
     "P = \\R. (!x:A y:B. R(x,y) ==> x IN s /\\ y IN t) /\\\n            (!x y y'. R(x,y) /\\ R(x,y') ==> (y = y')) /\\\n            (!x x' y. R(x,y) /\\ R(x',y) ==> (x = x'))")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other variants like "trichotomy of cardinals" now follow easily.          *)
(* ------------------------------------------------------------------------- *)

let CARD_LET_TOTAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t \/ t <_c s`,
  ("@binding:Library/card.ml:283:4:CARD_LET_TOTAL:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t \/ t <_c s) by (REWRITE_TAC [lt_c] THEN MESON_TAC [CARD_LE_TOTAL]);
|miz}));;

let CARD_LTE_TOTAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <_c t \/ t <=_c s`,
  ("@binding:Library/card.ml:287:4:CARD_LTE_TOTAL:0", {miz|!(s:A->bool) (t:B->bool). (s <_c t \/ t <=_c s) by (REWRITE_TAC [lt_c] THEN MESON_TAC [CARD_LE_TOTAL]);
|miz}));;

let CARD_LT_TOTAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s =_c t \/ s <_c t \/ t <_c s`,
  ("@binding:Library/card.ml:291:4:CARD_LT_TOTAL:0", {miz|!(s:A->bool) (t:B->bool). (s =_c t \/ s <_c t \/ t <_c s) by (REWRITE_TAC [lt_c; GSYM CARD_LE_ANTISYM] THEN MESON_TAC [CARD_LE_TOTAL]);
|miz}));;

let CARD_NOT_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. ~(s <=_c t) <=> t <_c s`,
  ("@binding:Library/card.ml:295:4:CARD_NOT_LE:0", {miz|!(s:A->bool) (t:B->bool). (~(s <=_c t) <=> t <_c s) by (REWRITE_TAC [lt_c] THEN MESON_TAC [CARD_LE_TOTAL]);
|miz}));;

let CARD_NOT_LT = Miz3_inline.prove
 (`!s:A->bool t:B->bool. ~(s <_c t) <=> t <=_c s`,
  ("@binding:Library/card.ml:299:4:CARD_NOT_LT:0", {miz|!(s:A->bool) (t:B->bool). (~(s <_c t) <=> t <=_c s) by (REWRITE_TAC [lt_c] THEN MESON_TAC [CARD_LE_TOTAL]);
|miz}));;

let CARD_LT_LE = Miz3_inline.prove
 (`!s t. s <_c t <=> s <=_c t /\ ~(s =_c t)`,
  ("@binding:Library/card.ml:303:4:CARD_LT_LE:0", {miz|!(s:?153158->bool) (t:?153159->bool). (s <_c t <=> s <=_c t /\ ~(s =_c t)) by (REWRITE_TAC [lt_c; GSYM CARD_LE_ANTISYM] THEN CONV_TAC TAUT);
|miz}));;

let CARD_LE_LT = Miz3_inline.prove
 (`!s t. s <=_c t <=> s <_c t \/ s =_c t`,
  ("@binding:Library/card.ml:307:4:CARD_LE_LT:0", {miz|!(s:?153184->bool) (t:?153185->bool). (s <=_c t <=> s <_c t \/ s =_c t)
proof
  let s be ?153184->bool;
  let t be ?153185->bool;
  ~(t <_c s) <=> s <_c t \/ s =_c t [sufficient] by (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [CARD_LT_LE] THEN REWRITE_TAC [DE_MORGAN_THM; CARD_NOT_LE; CARD_EQ_SYM]);
qed by REWRITE_TAC [GSYM CARD_NOT_LT], sufficient;
|miz}));;

let CARD_LE_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> (s <=_c t <=> s' <=_c t')`,
  ("@binding:Library/card.ml:313:4:CARD_LE_CONG:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s =_c s' /\ t =_c t' ==> (s <=_c t <=> s' <=_c t'))
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  (s' <=_c s /\ s <=_c t ==> s' <=_c t) /\
  (s' <=_c t /\ t <=_c t' ==> s' <=_c t') /\
  (s <=_c s' /\ s' <=_c t' ==> s <=_c t') /\
  (s <=_c t' /\ t' <=_c t ==> s <=_c t) [sufficient3] by REWRITE_TAC [CARD_LE_TRANS];
  exists x y.
      (s' <=_c s /\ s <=_c t ==> x) /\
      (x /\ t <=_c t' ==> s' <=_c t') /\
      (s <=_c s' /\ s' <=_c t' ==> y) /\
      (y /\ t' <=_c t ==> s <=_c t) [sufficient2] by MAP_EVERY EXISTS_TAC
    [`(s':B->bool) <=_c (t:C->bool)`;
    `(s:A->bool) <=_c (t':D->bool)`], sufficient3;
  (s <=_c s' /\ s' <=_c s) /\ t <=_c t' /\ t' <=_c t
  ==> (s <=_c t <=> s' <=_c t') [sufficient] by MATCH_MP_TAC
    (TAUT
       `!x y. (b /\ e ==> x) /\ (x /\ c ==> f) /\ (a /\ f ==> y) /\ (y /\ d ==> e)
            ==> (a /\ b) /\ (c /\ d) ==> (e <=> f)`), sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_LT_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> (s <_c t <=> s' <_c t')`,
  ("@binding:Library/card.ml:325:4:CARD_LT_CONG:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s =_c s' /\ t =_c t' ==> (s <_c t <=> s' <_c t'))
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  assume s =_c s' /\ t =_c t' [hyp];
  t =_c t' /\ s =_c s' [sufficient3] by ASM_REWRITE_TAC [], hyp;
  t <=_c s <=> t' <=_c s' [sufficient2] by MATCH_MP_TAC CARD_LE_CONG, sufficient3;
  ~(t <=_c s) <=> ~(t' <=_c s') [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [GSYM CARD_NOT_LE], sufficient;
|miz}));;

let CARD_EQ_TRANS = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
       s =_c t /\ t =_c u ==> s =_c u`,
  ("@binding:Library/card.ml:332:4:CARD_EQ_TRANS:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s =_c t /\ t =_c u ==> s =_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [first]
    assume s <=_c t [hyp];
    assume t <=_c s [hyp2];
    assume t <=_c u [hyp3];
    assume u <=_c t [hyp4];
    thus s <=_c u by ASM_MESON_TAC [CARD_LE_TRANS], hyp, hyp2, hyp3, hyp4;
  end;
  now [second]
    assume s <=_c t [hyp5];
    assume t <=_c s [hyp6];
    assume t <=_c u [hyp7];
    assume u <=_c t [hyp8];
    thus u <=_c s by ASM_MESON_TAC [CARD_LE_TRANS], hyp5, hyp6, hyp7, hyp8;
  end;
  (s <=_c t /\ t <=_c s) /\ t <=_c u /\ u <=_c t ==> s <=_c u /\ u <=_c s [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> (s =_c t <=> s' =_c t')`,
  ("@binding:Library/card.ml:338:4:CARD_EQ_CONG:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s =_c s' /\ t =_c t' ==> (s =_c t <=> s' =_c t'))
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  assume s =_c s' /\ t =_c t' [hyp];
  now [forward]
    assume s =_c t [hyp2];
    thus s' =_c t' by (TRANS_CHAIN_TAC CARD_EQ_TRANS
      [`t:C->bool`; `s:A->bool`] THEN ASM_MESON_TAC [CARD_EQ_SYM]), hyp, hyp2;
  end;
  now [backward]
    assume s' =_c t' [hyp3];
    thus s =_c t by (TRANS_CHAIN_TAC CARD_EQ_TRANS
      [`s':B->bool`; `t':D->bool`] THEN ASM_MESON_TAC [CARD_EQ_SYM]), hyp, hyp3;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finiteness and infiniteness in terms of cardinality of N.                 *)
(* ------------------------------------------------------------------------- *)

let INFINITE_CARD_LE = Miz3_inline.prove
 (`!s:A->bool. INFINITE s <=> (UNIV:num->bool) <=_c s`,
  ("@binding:Library/card.ml:350:4:INFINITE_CARD_LE:0", {miz|!(s:A->bool). (INFINITE s <=> (:num) <=_c s) by REWRITE_TAC [INFINITE_ENUMERATE_SUBSET; le_c; IN_UNIV];
|miz}));;

let FINITE_CARD_LT = Miz3_inline.prove
 (`!s:A->bool. FINITE s <=> s <_c (UNIV:num->bool)`,
  ("@binding:Library/card.ml:354:4:FINITE_CARD_LT:0", {miz|!(s:A->bool). (FINITE s <=> s <_c (:num)) by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [GSYM INFINITE; CARD_NOT_LT; INFINITE_CARD_LE]);
|miz}));;

let CARD_LE_SUBSET = Miz3_inline.prove
 (`!s:A->bool t. s SUBSET t ==> s <=_c t`,
  ("@binding:Library/card.ml:359:4:CARD_LE_SUBSET:0", {miz|!(s:A->bool) t. (s SUBSET t ==> s <=_c t) by (REWRITE_TAC [SUBSET; le_c] THEN METIS_TAC [I_THM]);
|miz}));;

let CARD_LE_UNIV = Miz3_inline.prove
 (`!s:A->bool. s <=_c (:A)`,
  ("@binding:Library/card.ml:363:4:CARD_LE_UNIV:0", {miz|!(s:A->bool). (s <=_c (:A))
proof
  let s be A->bool;
  s SUBSET (:A) [sufficient] by REWRITE_TAC [SUBSET_UNIV];
qed by MATCH_MP_TAC CARD_LE_SUBSET, sufficient;
|miz}));;

let CARD_LE_EQ_SUBSET = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t <=> ?u. u SUBSET t /\ (s =_c u)`,
  ("@binding:Library/card.ml:367:4:CARD_LE_EQ_SUBSET:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t <=> (exists u. u SUBSET t /\ s =_c u))
proof
  let s be A->bool;
  let t be B->bool;
  s <=_c t ==> (exists u. u SUBSET t /\ s =_c u) [forward]
  proof
    now [sufficient2]
      let f be A->B;
      assume forall x. x IN s ==> f x IN t [hyp];
      assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp2];
      thus exists u.
          u SUBSET t /\
          (exists f.
               (forall x. x IN s ==> f x IN u) /\
               (forall y. y IN u ==> (existsunique x. x IN s /\ f x = y)))
      proof
        exists u f.
            u SUBSET t /\
            (forall x. x IN s ==> f x IN u) /\
            (forall y. y IN u ==> (existsunique x. x IN s /\ f x = y)) [sufficient3]
        proof
          take IMAGE f s;
          take f;
        qed by (REWRITE_TAC [IN_IMAGE; SUBSET] THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient3;
    end;
    (exists f.
         (forall x. x IN s ==> f x IN t) /\
         (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
    ==> (exists u.
             u SUBSET t /\
             (exists f.
                  (forall x. x IN s ==> f x IN u) /\
                  (forall y.
                       y IN u ==> (existsunique x. x IN s /\ f x = y)))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), sufficient2;
  qed by REWRITE_TAC [le_c; eq_c], sufficient;
  (exists u. u SUBSET t /\ s =_c u) ==> s <=_c t [backward]
  proof
    now [sufficient4]
      let u be B->bool;
      assume u SUBSET t [hyp3];
      assume s =_c u [hyp4];
      thus s <=_c t
      proof
        u <=_c t [fact] by MATCH_MP CARD_LE_SUBSET, hyp3;
        s =_c u /\ t =_c t [sufficient7] by ASM_REWRITE_TAC [CARD_LE_CONG; CARD_EQ_REFL], hyp4;
        s <=_c t <=> u <=_c t [sufficient6] by MATCH_MP_TAC CARD_LE_CONG, sufficient7;
        u <=_c t ==> s <=_c t [sufficient5] by MATCH_MP_TAC (TAUT `(a <=> b) ==> b ==> a`), sufficient6;
      qed by MATCH_MP_TAC, sufficient5, fact;
    end;
  qed by REPEAT STRIP_TAC, sufficient4;
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_LE_EQ_SUBSET_UNIV = Miz3_inline.prove
 (`!s:A->bool. (?t:B->bool. t =_c s) <=> s <=_c (:B)`,
  ("@binding:Library/card.ml:382:4:CARD_LE_EQ_SUBSET_UNIV:0", {miz|!(s:A->bool). ((?(t :B->bool). t =_c s) <=> s <=_c (:B)) by (REWRITE_TAC [CARD_LE_EQ_SUBSET; SUBSET_UNIV] THEN MESON_TAC [CARD_EQ_SYM]);
|miz}));;

let CARD_INFINITE_CONG = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s =_c t ==> (INFINITE s <=> INFINITE t)`,
  ("@binding:Library/card.ml:387:4:CARD_INFINITE_CONG:0", {miz|!(s:A->bool) (t:B->bool). (s =_c t ==> (INFINITE s <=> INFINITE t))
proof
  (!(s :A->bool).
   (!(t :B->bool). s =_c t ==> ((:num) <=_c s <=> (:num) <=_c t))) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    assume s =_c t [hyp];
    (:num) =_c (:num) /\ s =_c t [sufficient2] by ASM_REWRITE_TAC [CARD_EQ_REFL], hyp;
  qed by MATCH_MP_TAC CARD_LE_CONG, sufficient2;
qed by REWRITE_TAC [INFINITE_CARD_LE], sufficient;
|miz}));;

let CARD_FINITE_CONG = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s =_c t ==> (FINITE s <=> FINITE t)`,
  ("@binding:Library/card.ml:392:4:CARD_FINITE_CONG:0", {miz|!(s:A->bool) (t:B->bool). (s =_c t ==> (FINITE s <=> FINITE t)) by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [GSYM INFINITE; CARD_INFINITE_CONG]);
|miz}));;

let CARD_LE_FINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE t /\ s <=_c t ==> FINITE s`,
  ("@binding:Library/card.ml:397:4:CARD_LE_FINITE:0", {miz|!(s:A->bool) (t:B->bool). (FINITE t /\ s <=_c t ==> FINITE s) by ASM_MESON_TAC [CARD_LE_EQ_SUBSET; FINITE_SUBSET; CARD_FINITE_CONG];
|miz}));;

let CARD_EQ_FINITE = Miz3_inline.prove
 (`!s t:A->bool. FINITE t /\ s =_c t ==> FINITE s`,
  ("@binding:Library/card.ml:401:4:CARD_EQ_FINITE:0", {miz|!(s:?154274->bool) (t:A->bool). (FINITE t /\ s =_c t ==> FINITE s) by (REWRITE_TAC [GSYM CARD_LE_ANTISYM] THEN MESON_TAC [CARD_LE_FINITE]);
|miz}));;

let CARD_EQ_INFINITE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool). INFINITE t /\ s =_c t ==> INFINITE s`,
  ("@binding:Library/card.ml:405:4:CARD_EQ_INFINITE:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ s =_c t ==> INFINITE s)
proof
  (!(s :A->bool). (!(t :B->bool). INFINITE t /\ t =_c s ==> INFINITE s)) [sufficient] by (REWRITE_TAC [INFINITE] THEN MESON_TAC [CARD_EQ_FINITE]);
qed by ONCE_REWRITE_TAC [CARD_EQ_SYM], sufficient;
|miz}));;

let CARD_LE_INFINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. INFINITE s /\ s <=_c t ==> INFINITE t`,
  ("@binding:Library/card.ml:410:4:CARD_LE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE s /\ s <=_c t ==> INFINITE t) by MESON_TAC [CARD_LE_FINITE; INFINITE];
|miz}));;

let CARD_LT_FINITE_INFINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE s /\ INFINITE t ==> s <_c t`,
  ("@binding:Library/card.ml:414:4:CARD_LT_FINITE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ INFINITE t ==> s <_c t) by (REWRITE_TAC [GSYM CARD_NOT_LE; INFINITE] THEN MESON_TAC [CARD_LE_FINITE]);
|miz}));;

let CARD_LE_FINITE_INFINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE s /\ INFINITE t ==> s <=_c t`,
  ("@binding:Library/card.ml:418:4:CARD_LE_FINITE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ INFINITE t ==> s <=_c t)
proof
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ INFINITE t [hyp];
  s <_c t [sufficient] by ASM_SIMP_TAC [CARD_LT_FINITE_INFINITE], hyp;
qed by MATCH_MP_TAC CARD_LT_IMP_LE, sufficient;
|miz}));;

let CARD_LE_CARD_IMP = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE t /\ s <=_c t ==> CARD s <= CARD t`,
  ("@binding:Library/card.ml:425:4:CARD_LE_CARD_IMP:0", {miz|!(s:A->bool) (t:B->bool). (FINITE t /\ s <=_c t ==> CARD s <= CARD t)
proof
  let s be A->bool;
  let t be B->bool;
  assume FINITE t /\ s <=_c t [hyp];
  FINITE t [part] by MESON_TAC, hyp;
  s <=_c t [part2] by MESON_TAC, hyp;
  FINITE s [fact] by ASM_MESON_TAC [CARD_LE_FINITE], part, part2;
  now [sufficient2]
    let f be A->B;
    assume forall x. x IN s ==> f x IN t [hyp2];
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp3];
    thus CARD s <= CARD t
    proof
      exists n. CARD s <= n /\ n <= CARD t [sufficient3]
      proof
        take CARD (IMAGE f s);
        thus CARD s <= CARD (IMAGE f s)
        proof
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE s [sufficient6] by ASM_REWRITE_TAC [], fact, hyp3;
          CARD (IMAGE f s) = CARD s [sufficient5] by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient6;
        qed by MATCH_MP_TAC (ARITH_RULE `(m = n:num) ==> n <= m`), sufficient5;
        thus CARD (IMAGE f s) <= CARD t
        proof
          IMAGE f s SUBSET t /\ FINITE t [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET; IN_IMAGE]), part, fact, hyp2, hyp3;
        qed by MATCH_MP_TAC CARD_SUBSET, sufficient4;
      end;
    qed by MATCH_MP_TAC LE_TRANS, sufficient3;
  end;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
  ==> CARD s <= CARD t [sufficient] by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), part, fact, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [le_c])), part, part2, fact, sufficient;
|miz}));;

let CARD_EQ_CARD_IMP = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE t /\ s =_c t ==> (CARD s = CARD t)`,
  ("@binding:Library/card.ml:439:4:CARD_EQ_CARD_IMP:0", {miz|!(s:A->bool) (t:B->bool). (FINITE t /\ s =_c t ==> CARD s = CARD t) by MESON_TAC [CARD_FINITE_CONG; LE_ANTISYM; CARD_LE_ANTISYM; CARD_LE_CARD_IMP];
|miz}));;

let CARD_LE_CARD = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE s /\ FINITE t ==> (s <=_c t <=> CARD s <= CARD t)`,
  ("@binding:Library/card.ml:443:4:CARD_LE_CARD:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> (s <=_c t <=> CARD s <= CARD t))
proof
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ FINITE t [hyp];
  CARD t = CARD s ==> t <=_c s ==> s <=_c t [sufficient6]
  proof
    assume CARD t = CARD s [hyp2];
    now [sufficient8]
      let u be A->bool;
      assume u SUBSET s [hyp3];
      assume t =_c u [hyp4];
      thus s <=_c t
      proof
        u = s [sufficient10] by ASM_MESON_TAC [CARD_SUBSET_EQ; CARD_EQ_CARD_IMP; CARD_EQ_SYM], hyp, hyp2, hyp3, hyp4;
        s =_c t [sufficient9] by SUBGOAL_THEN `u:A->bool = s`
          (fun th -> ASM_MESON_TAC [th; CARD_EQ_SYM]), hyp, hyp2, hyp3, hyp4, sufficient10;
      qed by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient9;
    end;
    (exists u. u SUBSET s /\ t =_c u) ==> s <=_c t [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC), hyp, hyp2, sufficient8;
  qed by GEN_REWRITE_TAC LAND_CONV [CARD_LE_EQ_SUBSET], hyp, hyp2, sufficient7;
  t <=_c s /\ ~(s <=_c t) ==> ~(CARD t = CARD s) [sufficient5] by MATCH_MP_TAC (TAUT `(c ==> a ==> b) ==> a /\ ~b ==> ~c`), sufficient6;
  t <=_c s /\ ~(s <=_c t) ==> CARD t <= CARD s /\ ~(CARD t = CARD s) [sufficient4] by ASM_SIMP_TAC [CARD_LE_CARD_IMP], hyp, sufficient5;
  t <_c s ==> CARD t < CARD s [sufficient3] by REWRITE_TAC [lt_c; LT_LE], sufficient4;
  ~(s <=_c t) ==> ~(CARD s <= CARD t) [sufficient2] by REWRITE_TAC [CARD_NOT_LE; NOT_LE], sufficient3;
  (s <=_c t ==> CARD s <= CARD t) /\
  (~(s <=_c t) ==> ~(CARD s <= CARD t)) [sufficient] by ASM_SIMP_TAC [CARD_LE_CARD_IMP], hyp, sufficient2;
qed by MATCH_MP_TAC (TAUT `(a ==> b) /\ (~a ==> ~b) ==> (a <=> b)`), sufficient;
|miz}));;

let CARD_EQ_CARD = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE s /\ FINITE t ==> (s =_c t <=> (CARD s = CARD t))`,
  ("@binding:Library/card.ml:458:4:CARD_EQ_CARD:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> (s =_c t <=> CARD s = CARD t)) by MESON_TAC [CARD_FINITE_CONG; LE_ANTISYM; CARD_LE_ANTISYM; CARD_LE_CARD];
|miz}));;

let CARD_LT_CARD = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE s /\ FINITE t ==> (s <_c t <=> CARD s < CARD t)`,
  ("@binding:Library/card.ml:463:4:CARD_LT_CARD:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> (s <_c t <=> CARD s < CARD t)) by SIMP_TAC [CARD_LE_CARD; GSYM NOT_LE; GSYM CARD_NOT_LE];
|miz}));;

let CARD_HAS_SIZE_CONG = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) n. s =_c t ==> (s HAS_SIZE n <=> t HAS_SIZE n)`,
  ("@binding:Library/card.ml:468:4:CARD_HAS_SIZE_CONG:0", {miz|!(s:A->bool) (t:B->bool) n. (s =_c t ==> (s HAS_SIZE n <=> t HAS_SIZE n)) by (REWRITE_TAC [HAS_SIZE] THEN MESON_TAC [CARD_EQ_CARD; CARD_FINITE_CONG]);
|miz}));;

let NUMSEG_CARD_LE = Miz3_inline.prove
 (`!(s:A->bool). (1..n) <=_c s <=> (FINITE s ==> n <= CARD s)`,
  ("@binding:Library/card.ml:473:4:NUMSEG_CARD_LE:0", {miz|parameter n be num;
(!(s :A->bool). (1..n <=_c s) = (FINITE s ==> n <= CARD s)) [1]
proof
  let s be A->bool;
  FINITE s ==> (1..n <=_c s) = (FINITE s ==> n <= CARD s) [2]
  proof
    assume FINITE s [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_LE_CARD; FINITE_NUMSEG; CARD_NUMSEG_1]),3;
  ~FINITE s ==> (1..n <=_c s) = (FINITE s ==> n <= CARD s) [4]
  proof
    assume ~FINITE s [5];
    1..n <=_c s [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_LE_FINITE_INFINITE; INFINITE; FINITE_NUMSEG]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_LE_CARD; FINITE_NUMSEG; CARD_NUMSEG_1]),5,6;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),2,4;
|miz}));;

let CARD_LE_IMAGE = Miz3_inline.prove
 (`!f s. IMAGE f s <=_c s`,
  ("@binding:Library/card.ml:479:4:CARD_LE_IMAGE:0", {miz|!(f:?154622->?154623) s. (IMAGE f s <=_c s) by (REWRITE_TAC [LE_C; FORALL_IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let CARD_LE_IMAGE_GEN = Miz3_inline.prove
 (`!f:A->B s t. t SUBSET IMAGE f s ==> t <=_c s`,
  ("@binding:Library/card.ml:483:4:CARD_LE_IMAGE_GEN:0", {miz|!(f:A->B) s t. (t SUBSET IMAGE f s ==> t <=_c s)
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume t SUBSET IMAGE f s [hyp];
qed by (TRANS_TAC CARD_LE_TRANS `IMAGE (f:A->B) s` THEN ASM_SIMP_TAC [CARD_LE_IMAGE; CARD_LE_SUBSET]), hyp;
|miz}));;

let CARD_EQ_IMAGE = Miz3_inline.prove
 (`!f:A->B s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> IMAGE f s =_c s`,
  ("@binding:Library/card.ml:488:4:CARD_EQ_IMAGE:0", {miz|!(f:A->B) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> IMAGE f s =_c s)
proof
  let f be A->B;
  let s be A->bool;
  assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp];
  exists f'.
      (forall x. x IN s ==> f' x IN IMAGE f s) /\
      (forall y. y IN IMAGE f s ==> (existsunique x. x IN s /\ f' x = y)) [sufficient2]
  proof
    take f;
  qed by ASM SET_TAC [], hyp;
  s =_c IMAGE f s [sufficient] by REWRITE_TAC [eq_c], sufficient2;
qed by ONCE_REWRITE_TAC [CARD_EQ_SYM], sufficient;
|miz}));;

let CARD_GE_PREIMAGE = Miz3_inline.prove
 (`!(f:A->B) s t.
        t SUBSET IMAGE f s ==> t <=_c {x | x IN s /\ f x IN t}`,
  ("@binding:Library/card.ml:495:4:CARD_GE_PREIMAGE:0", {miz|!(f:A->B) s t. (t SUBSET IMAGE f s ==> t <=_c {x | x IN s /\ f x IN t})
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume t SUBSET IMAGE f s [hyp];
  exists g.
      forall x.
          x IN t ==> (exists y. y IN {x | x IN s /\ f x IN t} /\ g y = x) [sufficient]
  proof
    take f;
  qed by ASM SET_TAC [], hyp;
qed by REWRITE_TAC [LE_C], sufficient;
|miz}));;

let CARD_LE_PREIMAGE = Miz3_inline.prove
 (`!(f:A->B) s t.
        (!x y. x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y)
        ==> {x | x IN s /\ f x IN t} <=_c t`,
  ("@binding:Library/card.ml:501:4:CARD_LE_PREIMAGE:0", {miz|!(f:A->B) s t. ((forall x y.
     x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y)
==> {x | x IN s /\ f x IN t} <=_c t)
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume forall x y.
      x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y [hyp];
  exists f'.
      (forall x. x IN {x | x IN s /\ f x IN t} ==> f' x IN t) /\
      (forall x y.
           x IN {x | x IN s /\ f x IN t} /\
           y IN {x | x IN s /\ f x IN t} /\
           f' x = f' y
           ==> x = y) [sufficient]
  proof
    take f;
  qed by ASM SET_TAC [], hyp;
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_EQ_PREIMAGE = Miz3_inline.prove
 (`!(f:A->B) s t.
     (!x y. x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y) /\
     t SUBSET IMAGE f s
     ==> {x | x IN s /\ f x IN t} =_c t`,
  ("@binding:Library/card.ml:508:4:CARD_EQ_PREIMAGE:0", {miz|!(f:A->B) s t. ((forall x y.
     x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y) /\
t SUBSET IMAGE f s
==> {x | x IN s /\ f x IN t} =_c t)
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume (forall x y.
       x IN s /\ y IN s /\ f x IN t /\ f y IN t /\ f x = f y ==> x = y) /\
  t SUBSET IMAGE f s [hyp];
  {x | x IN s /\ f x IN t} <=_c t /\ t <=_c {x | x IN s /\ f x IN t} [sufficient]
  proof
    thus {x | x IN s /\ f x IN t} <=_c t by MATCH_MP_TAC CARD_LE_PREIMAGE, hyp;
    thus t <=_c {x | x IN s /\ f x IN t} by MATCH_MP_TAC CARD_GE_PREIMAGE, hyp;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_LE_IMAGES = Miz3_inline.prove
 (`!(f:A->B) (g:A->C) s.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
        ==> IMAGE f s <=_c IMAGE g s`,
  ("@binding:Library/card.ml:517:4:CARD_LE_IMAGES:0", {miz|!(f:A->B) (g:A->C) s. ((forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
==> IMAGE f s <=_c IMAGE g s)
proof
  let f be A->B;
  let g be A->C;
  let s be A->bool;
  forall h.
      (forall x. x IN s ==> f x = h (g x)) ==> IMAGE f s <=_c IMAGE g s [sufficient]
  proof
    let h be C->B;
    assume forall x. x IN s ==> f x = h (g x) [hyp];
    IMAGE f s = IMAGE h (IMAGE g s) [first] by ASM SET_TAC [], hyp;
    IMAGE h (IMAGE g s) <=_c IMAGE g s [second] by REWRITE_TAC [CARD_LE_IMAGE];
  qed by SUBGOAL_THEN `IMAGE f s = IMAGE (h:C->B) (IMAGE (g:A->C) s)`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [FUNCTION_FACTORS_LEFT_GEN; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let CARD_EQ_IMAGES = Miz3_inline.prove
 (`!(f:A->B) (g:A->C) s.
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
        ==> IMAGE f s =_c IMAGE g s`,
  ("@binding:Library/card.ml:527:4:CARD_EQ_IMAGES:0", {miz|!(f:A->B) (g:A->C) s. ((forall x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
==> IMAGE f s =_c IMAGE g s)
proof
  let f be A->B;
  let g be A->C;
  let s be A->bool;
  assume forall x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y) [hyp];
  IMAGE f s <=_c IMAGE g s /\ IMAGE g s <=_c IMAGE f s [sufficient]
  proof
    thus IMAGE f s <=_c IMAGE g s
    proof
      forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y [sufficient3] by ASM_MESON_TAC [], hyp;
    qed by MATCH_MP_TAC CARD_LE_IMAGES, sufficient3;
    thus IMAGE g s <=_c IMAGE f s
    proof
      forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y [sufficient2] by ASM_MESON_TAC [], hyp;
    qed by MATCH_MP_TAC CARD_LE_IMAGES, sufficient2;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let LE_C_IMAGE = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s <=_c t <=> s = {} \/ ?f. IMAGE f t = s`,
  ("@binding:Library/card.ml:534:4:LE_C_IMAGE:0", {miz|(!(s :A->bool).
 (!(t :B->bool). (s <=_c t) = (s = {} \/ (?f. IMAGE f t = s)))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool). (s <=_c t) = (s = {} \/ (?f. IMAGE f t = s)))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    s = {} ==> (s <=_c t) = (s = {} \/ (?f. IMAGE f t = s)) [3]
    proof
      assume s = {} [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CARD_EMPTY_LE]),4;
    ~(s = {}) ==> (s <=_c t) = (s = {} \/ (?f. IMAGE f t = s)) [5]
    proof
      assume ~(s = {}) [6];
      !a. a IN s ==> s <=_c t ==> (?f. IMAGE f t = s) [7]
      proof
        let a be A;
        assume a IN s [8];
        !f.
            (!x. x IN s ==> (?y. y IN t /\ f y = x))
            ==> (?f. IMAGE f t = s) [9]
        proof
          let f be B->A;
          assume !x. x IN s ==> (?y. y IN t /\ f y = x) [10];
          IMAGE (\x. if f x IN s then f x else a) t = s [11]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x. if (f:B->A) x IN s then f x else a")),8,10,11;
        (?g. !x. x IN s ==> (?y. y IN t /\ g y = x))
        ==> (?f. IMAGE f t = s) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f:B->A"))),8,9;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_C]),8,12;
      s <=_c t ==> (?f. IMAGE f t = s) [13] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "a:A"))
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),6,7;
      (!(f :B->A). IMAGE f t <=_c t) [14]
      proof
        let f be B->A;
      qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CARD_LE_IMAGE]),6;
      (?f. IMAGE f t = s) ==> s <=_c t [15]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN ((o) SUBST1_TAC SYM))),6,14;
      (s <=_c t) = (?f. IMAGE f t = s) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CARD_EMPTY_LE]),6,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LE_C_IMAGE_SUBSET = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t <=> ?f. s SUBSET IMAGE f t`,
  ("@binding:Library/card.ml:548:4:LE_C_IMAGE_SUBSET:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t <=> (exists f. s SUBSET IMAGE f t))
proof
  let s be A->bool;
  let t be B->bool;
  s <=_c t ==> (exists f. s SUBSET IMAGE f t) [forward] by (REWRITE_TAC [LE_C_IMAGE] THEN MESON_TAC [EMPTY_SUBSET; SUBSET_REFL]);
  (exists f. s SUBSET IMAGE f t) ==> s <=_c t [backward]
  proof
    now [sufficient]
      let f be B->A;
      thus s <=_c IMAGE f t ==> s <=_c t
      proof
        IMAGE f t <=_c t [sufficient2] by REWRITE_TAC [CARD_LE_IMAGE];
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient2;
    end;
  qed by DISCH_THEN (CHOOSE_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET))), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_LE_SING = Miz3_inline.prove
 (`!(c:B) (s:A->bool). s <=_c {c} <=> ?a. s SUBSET {a}`,
  ("@binding:Library/card.ml:556:4:CARD_LE_SING:0", {miz|(!(c :B). (!(s :A->bool). (s <=_c {c}) = (?a. s SUBSET {a}))) [1]
proof
  let c be B;
  let s be A->bool;
  FINITE s ==> (s <=_c {c}) = (?a. s SUBSET {a}) [2]
  proof
    assume FINITE s [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_LE_CARD; FINITE_SING; GSYM CARD_LE_1; CARD_SING]),3;
  ~FINITE s ==> (s <=_c {c}) = (?a. s SUBSET {a}) [4]
  proof
    assume ~FINITE s [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [FINITE_SUBSET; FINITE_SING; CARD_LE_FINITE]),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),2,4;
|miz}));;

let CARD_SING_LE = Miz3_inline.prove
 (`!a:A s:B->bool. {a} <=_c s <=> ~(s = {})`,
  ("@binding:Library/card.ml:562:4:CARD_SING_LE:0", {miz|(!(a :A). (!(s :B->bool). ({a} <=_c s) = ~(s = {}))) [1]
proof
  let a be A;
  let s be B->bool;
  s = {} ==> ({a} <=_c s) = ~(s = {}) [2]
  proof
    assume s = {} [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CARD_LE_EMPTY; NOT_INSERT_EMPTY]),3;
  ~(s = {}) ==> ({a} <=_c s) = ~(s = {}) [4]
  proof
    assume ~(s = {}) [5];
    !b. b IN s ==> {a} <=_c s [6]
    proof
      let b be B;
      assume b IN s [7];
      (!x. x IN {a} ==> (\x. b) x IN s) /\
      (!x y. x IN {a} /\ y IN {a} /\ (\x. b) x = (\x. b) y ==> x = y) [8]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_SING])),7;
      ?f.
          (!x. x IN {a} ==> f x IN s) /\
          (!x y. x IN {a} /\ y IN {a} /\ f x = f y ==> x = y) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(\\x. b):A->B")),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [le_c]),7,9;
    {a} <=_c s [10] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "b:B"))
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CARD_LE_EMPTY; NOT_INSERT_EMPTY]),5,10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "s:B->bool = {}")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Strict cardinal comparability on a given type is a wellfounded relation.  *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_ORDINAL_EXISTS = Miz3_inline.prove
 (`!s:A->bool. ?l:A->A->bool. ordinal l /\ fld l =_c s`,
  ("@binding:Library/card.ml:576:4:CARD_EQ_ORDINAL_EXISTS:0", {miz|(!(s :A->bool). (?(l :A->A->bool). ordinal l /\ fld l =_c s)) [1]
proof
  let s be A->bool;
  (?(l :A->A->bool). ordinal l /\ (!x. fld l x)) [2]
    by REWRITE_TAC [WO_ORDINAL];
  (!(l :A->A->bool).
   (!x. fld l x)
   ==> ordinal l
   ==> (?(l :A->A->bool). ordinal l /\ fld l =_c s)) [3]
  proof
    let l be A->A->bool;
    assume !x. fld l x [4];
    assume ordinal l [5];
    woset (l :A->A->bool)
    ==> (woset (l :A->A->bool) /\ fld (l :A->A->bool) = (:A)
    ==> (?f.
        (!x y.
             x IN s /\ y IN s
             ==> (l :A->A->bool) (f x) (f y) = (l :A->A->bool) x y) /\
        (!x y.
             y IN IMAGE f s /\ (l :A->A->bool) x y ==> x IN IMAGE f s)))
    ==> (?(l :A->A->bool). ordinal l /\ fld l =_c s) [6]
    proof
      assume woset l [7];
      !f.
          (!x y.
               y IN IMAGE f s /\ (l :A->A->bool) x y ==> x IN IMAGE f s)
          ==> (!x y.
                   x IN s /\ y IN s
                   ==> (l :A->A->bool) (f x) (f y) =
                       (l :A->A->bool) x y)
          ==> (?(l :A->A->bool). ordinal l /\ fld l =_c s) [8]
      proof
        let f be A->A;
        assume !x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s [9];
        assume !x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y [10];
        ordinal l
        ==> (!x. fld l x)
        ==> (!x. x IN fld l ==> l x x) /\
            (!x y z. l x y /\ l y z ==> l x z) /\
            (!x y. l x y /\ l y x ==> x = y) /\
            (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
            (!s.
                 s SUBSET fld l /\ ~(s = {})
                 ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
        ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y)
        ==> (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)
        ==> (!x y.
                 (x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) =
                 (l x y /\ y IN IMAGE f s)) [11] from SET_TAC [];
        ordinal l
        ==> (!x. fld l x)
        ==> woset l
        ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y)
        ==> (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)
        ==> (!x y.
                 (x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) =
                 (l x y /\ y IN IMAGE f s)) [12]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),11;
        !x y.
            (x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) =
            (l x y /\ y IN IMAGE f s) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,7,10,9,12;
        (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) inseg l [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [inseg; FLD_RESTRICT]),5,4,7,10,9,13;
        ordinal (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] INSEG_ORDINAL)))),5,4,7,10,9,14;
        ordinal l
        ==> (!x. fld l x)
        ==> (!x. x IN fld l ==> l x x) /\
            (!x y z. l x y /\ l y z ==> l x z) /\
            (!x y. l x y /\ l y x ==> x = y) /\
            (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
            (!s.
                 s SUBSET fld l /\ ~(s = {})
                 ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
        ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y)
        ==> (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)
        ==> (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [16]
          from SET_TAC [];
        ordinal l
        ==> (!x. fld l x)
        ==> woset l
        ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y)
        ==> (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)
        ==> (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [17]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),16;
        !x y. x IN s /\ y IN s /\ f x = f y ==> x = y [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,7,10,9,17;
        IMAGE f s =_c s [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMAGE),5,4,7,10,9,18;
        (\x. fld (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) x) =_c
        s [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FLD_RESTRICT; SET_RULE (parse_term "(\\x. x IN s) = s")]),5,4,7,10,9,19;
        fld (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) =_c s [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX]),5,4,7,10,9,20;
        ordinal (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) /\
        fld (\x y. x IN IMAGE f s /\ y IN IMAGE f s /\ l x y) =_c s [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,7,10,9,15,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\x y. x IN IMAGE (f:A->A) s /\\ y IN IMAGE f s /\\ l x y")),5,4,7,10,9,22;
      (?f.
           (!x y.
                x IN s /\ y IN s
                ==> (l :A->A->bool) (f x) (f y) = (l :A->A->bool) x y) /\
           (!x y.
                y IN IMAGE f s /\ (l :A->A->bool) x y
                ==> x IN IMAGE f s))
      ==> (?(l :A->A->bool). ordinal l /\ fld l =_c s) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:A->A") STRIP_ASSUME_TAC)),5,4,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SET_RULE (parse_term "s = UNIV <=> !x. s x")]),5,4,7,23;
    (woset (l :A->A->bool) /\ fld (l :A->A->bool) = (:A)
    ==> (?f.
    (!x y.
         x IN s /\ y IN s
         ==> (l :A->A->bool) (f x) (f y) = (l :A->A->bool) x y) /\
    (!x y. y IN IMAGE f s /\ (l :A->A->bool) x y ==> x IN IMAGE f s)))
    ==> (?(l :A->A->bool). ordinal l /\ fld l =_c s) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ((o) ASSUME_TAC CONJUNCT1) (REWRITE_RULE [ordinal]))),5,4,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "l:A->A->bool"; parse_term "s:A->bool"]
     SUBWOSET_ISO_INSEG)),5,4,24;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "?l:A->A->bool. ordinal l /\\ !x. fld l x")
  STRIP_ASSUME_TAC),2,3;
|miz}));;

let WF_CARD_LT = Miz3_inline.prove
 (`WF((<_c):(A->bool)->(A->bool)->bool)`,
  ("@binding:Library/card.ml:594:4:WF_CARD_LT:0", {miz|(WF :((A->bool)->(A->bool)->bool)->bool) (<_c)
proof
  (?(w :(A->bool)->A->A->bool).
   (forall s. ordinal (w s)) /\ (forall s. fld (w s) =_c s)) [first] by REWRITE_TAC [AND_FORALL_THM; GSYM SKOLEM_THM; CARD_EQ_ORDINAL_EXISTS];
  now [second]
    let w be (A->bool)->A->A->bool;
    assume forall s. ordinal (w s) [hyp];
    assume forall s. fld (w s) =_c s [hyp2];
    thus (WF :((A->bool)->(A->bool)->bool)->bool) (<_c)
    proof
      now [sufficient4]
        let s t be A->bool;
        thus s <_c t ==> woset (w s) /\ woset (w t) /\ w s inseg w t /\ ~(w s = w t)
        proof
          assume s <_c t [hyp3];
          ~(w t inseg w s) /\
          (~(w t inseg w s) /\ w s inseg w t ==> w s inseg w t /\ ~(w s = w t)) [sufficient8]
          proof
            thus ~(w t inseg w s)
            proof
              t =_c fld (w t) [sufficient17] by (ONCE_REWRITE_TAC [CARD_EQ_SYM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3;
              t <=_c fld (w t) [sufficient16] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient17;
              s <_c t /\ t <=_c fld (w t) [sufficient15] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient16;
              s <_c fld (w t) [sufficient14] by TRANS_TAC CARD_LTE_TRANS `t:A->bool`, hyp, hyp2, hyp3, sufficient15;
              fld (w s) <=_c s /\ s <_c fld (w t) [sufficient13] by ASM_SIMP_TAC [CARD_EQ_IMP_LE], hyp, hyp2, hyp3, sufficient14;
              fld (w s) <_c fld (w t) [sufficient12] by TRANS_TAC CARD_LET_TRANS `s:A->bool`, hyp, hyp2, hyp3, sufficient13;
              fld (w t) <=_c fld (w s) ==> false [sufficient11] by REWRITE_TAC [CARD_NOT_LE], sufficient12;
              ~(fld (w t) SUBSET fld (w s)) [sufficient10] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET)), hyp, hyp2, hyp3, sufficient11;
              (forall x. fld (w t) x ==> fld (w s) x) ==> false [sufficient9] by REWRITE_TAC
                [SET_RULE `(!x. s x ==> t x) <=> s SUBSET t`; ETA_AX], sufficient10;
            qed by DISCH_THEN ((o) MP_TAC (MATCH_MP INSEG_SUBSET_FLD)), hyp, hyp2, hyp3, sufficient9;
            thus ~(w t inseg w s) /\ w s inseg w t ==> w s inseg w t /\ ~(w s = w t) by MESON_TAC [INSEG_REFL], hyp, hyp2, hyp3;
          end;
          w t inseg w s \/ w s inseg w t ==> w s inseg w t /\ ~(w s = w t) [sufficient7] by MATCH_MP_TAC (TAUT `~p /\ (~p /\ q ==> r) ==> p \/ q ==> r`), sufficient8;
          (ordinal (w s) /\ ordinal (w t) ==> w t inseg w s \/ w s inseg w t)
          ==> w s inseg w t /\ ~(w s = w t) [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient7;
          w s inseg w t /\ ~(w s = w t) [sufficient5] by MP_TAC
            (ISPECL
               [`(w:(A->bool)->A->A->bool) s`;
               `(w:(A->bool)->A->A->bool) t`] ORDINAL_CHAINED), hyp, hyp2, hyp3, sufficient6;
        qed by ASM_SIMP_TAC [ORDINAL_IMP_WOSET], hyp, hyp2, hyp3, sufficient5;
      end;
      forall x y.
          x <_c y
          ==> woset (w x) /\ woset (w y) /\ w x inseg w y /\ ~(w x = w y) [sufficient3] by MAP_EVERY X_GEN_TAC [`s:A->bool`; `t:A->bool`], hyp, hyp2, sufficient4;
      forall x y.
          x <_c y
          ==> (\x x'.
                   (\x y. woset x /\ woset y /\ x inseg y /\ ~(x = y)) (w x)
                   (w x'))
              x
              y [sufficient2] by REWRITE_TAC [], sufficient3;
      (WF :((A->bool)->(A->bool)->bool)->bool)
      (\x x'.
           (\x y. woset x /\ woset y /\ x inseg y /\ ~(x = y)) (w x) (w x'))
      ==> (WF :((A->bool)->(A->bool)->bool)->bool) (<_c) [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] WF_SUBSET), sufficient2;
    qed by MP_TAC
      (ISPEC `w:(A->bool)->A->A->bool`
         (MATCH_MP WF_MEASURE_GEN
            (INST_TYPE [((parse_type "B"), (parse_type "A"))] WF_INSEG_WOSET))), hyp, hyp2, sufficient;
  end;
qed by SUBGOAL_THEN
  `?w:(A->bool)->A->A->bool. (!s. ordinal(w s)) /\ (!s. fld(w s) =_c s)`
  STRIP_ASSUME_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinal arithmetic operations.                                           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("+_c",(16,"right"));;
parse_as_infix("*_c",(20,"right"));;

let add_c = new_definition
  `s +_c t = {INL x | x IN s} UNION {INR y | y IN t}`;;

let mul_c = new_definition
  `s *_c t = {(x,y) | x IN s /\ y IN t}`;;

(* ------------------------------------------------------------------------- *)
(* Congruence properties for the arithmetic operators.                       *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_ADD = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s <=_c s' /\ t <=_c t' ==> s +_c t <=_c s' +_c t'`,
  ("@binding:Library/card.ml:639:4:CARD_LE_ADD:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s <=_c s' /\ t <=_c t' ==> s +_c t <=_c s' +_c t')
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  now [sufficient2]
    let g be C->D;
    let f be A->B;
    assume forall x. x IN s ==> f x IN s' [hyp];
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp2];
    assume forall x. x IN t ==> g x IN t' [hyp3];
    assume forall x y. x IN t /\ y IN t /\ g x = g y ==> x = y [hyp4];
    thus exists f.
        (forall x.
             x IN {INL x | x IN s} UNION {INR y | y IN t}
             ==> f x IN {INL x | x IN s'} UNION {INR y | y IN t'}) /\
        (forall x y.
             x IN {INL x | x IN s} UNION {INR y | y IN t} /\
             y IN {INL x | x IN s} UNION {INR y | y IN t} /\
             f x = f y
             ==> x = y)
    proof
      forall h.
          (forall x. h (INL x) = INL (f x)) /\
          (forall y. h (INR y) = INR (g y))
          ==> (forall x.
                   x IN {INL x | x IN s} UNION {INR y | y IN t}
                   ==> h x IN {INL x | x IN s'} UNION {INR y | y IN t'}) /\
              (forall x y.
                   x IN {INL x | x IN s} UNION {INR y | y IN t} /\
                   y IN {INL x | x IN s} UNION {INR y | y IN t} /\
                   h x = h y
                   ==> x = y) [sufficient4]
      proof
        let h be A+C->B+D;
        assume (forall x. h (INL x) = INL (f x)) /\ (forall y. h (INR y) = INR (g y)) [hyp5];
        (forall x.
             (exists x'. x' IN s /\ x = INL x') \/
             (exists y. y IN t /\ x = INR y)
             ==> (exists x'. x' IN s' /\ h x = INL x') \/
                 (exists y. y IN t' /\ h x = INR y)) /\
        (forall x y.
             ((exists x'. x' IN s /\ x = INL x') \/
              (exists y. y IN t /\ x = INR y)) /\
             ((exists x. x IN s /\ y = INL x) \/
              (exists y'. y' IN t /\ y = INR y')) /\
             h x = h y
             ==> x = y) [sufficient5]
        proof
          thus forall x.
              (exists x'. x' IN s /\ x = INL x') \/
              (exists y. y IN t /\ x = INR y)
              ==> (exists x'. x' IN s' /\ h x = INL x') \/
                  (exists y. y IN t' /\ h x = INR y)
          proof
            let x be A+C;
          qed by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
          thus forall x y.
              ((exists x'. x' IN s /\ x = INL x') \/
               (exists y. y IN t /\ x = INR y)) /\
              ((exists x. x IN s /\ y = INL x) \/
               (exists y'. y' IN t /\ y = INR y')) /\
              h x = h y
              ==> x = y
          proof
            let x y be A+C;
            now [branch]
              let x' x'' be A;
              assume x' IN s [hyp6];
              assume x = INL x' [hyp7];
              assume x'' IN s [hyp8];
              assume y = INL x'' [hyp9];
              thus (INL :B->B+D) (f x') = (INL :B->B+D) (f x'')
              ==> (INL :A->A+C) x' = (INL :A->A+C) x'' by (ASM_REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
            end;
            now [branch2]
              let x' be A;
              let y' be C;
              thus INL (f x') = INR (g y') ==> INL x' = INR y' by ASM_REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE];
            end;
            now [branch3]
              let y' be C;
              let x' be A;
              thus INR (g y') = INL (f x') ==> INR y' = INL x' by ASM_REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE];
            end;
            now [branch4]
              let y' y'' be C;
              assume y' IN t [hyp18];
              assume x = INR y' [hyp19];
              assume y'' IN t [hyp20];
              assume y = INR y'' [hyp21];
              thus (INR :D->B+D) (g y') = (INR :D->B+D) (g y'')
              ==> (INR :C->A+C) y' = (INR :C->A+C) y'' by (ASM_REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp18, hyp19, hyp20, hyp21;
            end;
          qed by REPEAT
            (then_ (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))
               (ASM_REWRITE_TAC [])), hyp, hyp2, hyp3, hyp4, hyp5, branch, branch2, branch3, branch4;
        end;
      qed by REWRITE_TAC [IN_UNION; IN_ELIM_THM], sufficient5;
      (exists h.
           (forall x. h (INL x) = INL (f x)) /\
           (forall y. h (INR y) = INR (g y)))
      ==> (exists f.
               (forall x.
                    x IN {INL x | x IN s} UNION {INR y | y IN t}
                    ==> f x IN {INL x | x IN s'} UNION {INR y | y IN t'}) /\
               (forall x y.
                    x IN {INL x | x IN s} UNION {INR y | y IN t} /\
                    y IN {INL x | x IN s} UNION {INR y | y IN t} /\
                    f x = f y
                    ==> x = y)) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by MP_TAC
      (prove_recursive_functions_exist sum_RECURSION
         `(!x. h(INL x) = INL((f:A->B) x)) /\ (!y. h(INR y) = INR((g:C->D) y))`), hyp, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists f.
       (forall x. x IN s ==> f x IN s') /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
  (exists f.
       (forall x. x IN t ==> f x IN t') /\
       (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
  ==> (exists f.
           (forall x.
                x IN {INL x | x IN s} UNION {INR y | y IN t}
                ==> f x IN {INL x | x IN s'} UNION {INR y | y IN t'}) /\
           (forall x y.
                x IN {INL x | x IN s} UNION {INR y | y IN t} /\
                y IN {INL x | x IN s} UNION {INR y | y IN t} /\
                f x = f y
                ==> x = y)) [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g:C->D` STRIP_ASSUME_TAC)), sufficient2;
qed by REWRITE_TAC [le_c; add_c], sufficient;
|miz}));;

let CARD_LE_MUL = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s <=_c s' /\ t <=_c t' ==> s *_c t <=_c s' *_c t'`,
  ("@binding:Library/card.ml:657:4:CARD_LE_MUL:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s <=_c s' /\ t <=_c t' ==> s *_c t <=_c s' *_c t')
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  now [sufficient2]
    let g be C->D;
    let f be A->B;
    assume forall x. x IN s ==> f x IN s' [hyp];
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp2];
    assume forall x. x IN t ==> g x IN t' [hyp3];
    assume forall x y. x IN t /\ y IN t /\ g x = g y ==> x = y [hyp4];
    thus exists f.
        (forall x.
             x IN {x,y | x IN s /\ y IN t}
             ==> f x IN {x,y | x IN s' /\ y IN t'}) /\
        (forall x y.
             x IN {x,y | x IN s /\ y IN t} /\
             y IN {x,y | x IN s /\ y IN t} /\
             f x = f y
             ==> x = y)
    proof
      (forall p1 p2.
           (exists x y. (x IN s /\ y IN t) /\ p1,p2 = x,y)
           ==> (exists x y. (x IN s' /\ y IN t') /\ f p1,g p2 = x,y)) /\
      (forall p1 p2 p1' p2'.
           (exists x y. (x IN s /\ y IN t) /\ p1,p2 = x,y) /\
           (exists x y. (x IN s /\ y IN t) /\ p1',p2' = x,y) /\
           f p1,g p2 = f p1',g p2'
           ==> p1,p2 = p1',p2') [sufficient4] by (REWRITE_TAC [PAIR_EQ] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4;
      (forall x.
           x IN {x,y | x IN s /\ y IN t}
           ==> (\(x,y). f x,g y) x IN {x,y | x IN s' /\ y IN t'}) /\
      (forall x y.
           x IN {x,y | x IN s /\ y IN t} /\
           y IN {x,y | x IN s /\ y IN t} /\
           (\(x,y). f x,g y) x = (\(x,y). f x,g y) y
           ==> x = y) [sufficient3] by REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM], sufficient4;
    qed by EXISTS_TAC (parse_term "\\(x,y). (f:A->B) x,(g:C->D) y"), hyp, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists f.
       (forall x. x IN s ==> f x IN s') /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
  (exists f.
       (forall x. x IN t ==> f x IN t') /\
       (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
  ==> (exists f.
           (forall x.
                x IN {x,y | x IN s /\ y IN t}
                ==> f x IN {x,y | x IN s' /\ y IN t'}) /\
           (forall x y.
                x IN {x,y | x IN s /\ y IN t} /\
                y IN {x,y | x IN s /\ y IN t} /\
                f x = f y
                ==> x = y)) [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "f:A->B") STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN (parse_term "g:C->D") STRIP_ASSUME_TAC)), sufficient2;
qed by REWRITE_TAC [le_c; mul_c], sufficient;
|miz}));;

let CARD_FUNSPACE_LE = Miz3_inline.prove
 (`(:A) <=_c (:A') /\ (:B) <=_c (:B') ==> (:A->B) <=_c (:A'->B')`,
  ("@binding:Library/card.ml:669:4:CARD_FUNSPACE_LE:0", {miz|(:A) <=_c (:A') /\ (:B) <=_c (:B') ==> (:A->B) <=_c (:A'->B') [1]
proof
  (!(g :B->B').
   (!(f :A->A').
    (!x y. g x = g y ==> x = y)
    ==> (!x y. f x = f y ==> x = y)
    ==> (?(f :(A->B)->A'->B'). !x y. f x = f y ==> x = y))) [2]
  proof
    let g be B->B';
    let f be A->A';
    assume !x y. g x = g y ==> x = y [3];
    assume !x y. f x = f y ==> x = y [4];
    ?f'. !x. f' (f x) = x [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM INJECTIVE_LEFT_INVERSE]),4,3;
    !f'. (!x. f' (f x) = x) ==> (?(f :(A->B)->A'->B'). !x y. f x = f y ==> x = y) [6]
    proof
      let f' be A'->A;
      assume !x. f' (f x) = x [7];
      !x y. (!x'. g (x (f' x')) = g (y (f' x'))) ==> (!x'. x x' = y x') [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,7;
      !x y. (\h. g o h o f') x = (\h. g o h o f') y ==> x = y [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [o_DEF; FUN_EQ_THM])),4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\h. (g:B->B') o (h:A->B) o (f':A'->A)")),4,3,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?f':A'->A. !x. f'(f x) = x") STRIP_ASSUME_TAC),4,3,5,6;
  (?(f :A->A'). !x y. f x = f y ==> x = y) /\
  (?(f :B->B'). !x y. f x = f y ==> x = y)
  ==> (?(f :(A->B)->A'->B'). !x y. f x = f y ==> x = y) [10] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "f:A->A'"))
     (X_CHOOSE_TAC (parse_term "g:B->B'")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; IN_UNIV]),10;
|miz}));;

let CARD_ADD_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> s +_c t =_c s' +_c t'`,
  ("@binding:Library/card.ml:678:4:CARD_ADD_CONG:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s =_c s' /\ t =_c t' ==> s +_c t =_c s' +_c t') by SIMP_TAC [CARD_LE_ADD; GSYM CARD_LE_ANTISYM];
|miz}));;

let CARD_MUL_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> s *_c t =_c s' *_c t'`,
  ("@binding:Library/card.ml:683:4:CARD_MUL_CONG:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (s =_c s' /\ t =_c t' ==> s *_c t =_c s' *_c t') by SIMP_TAC [CARD_LE_MUL; GSYM CARD_LE_ANTISYM];
|miz}));;

let CARD_FUNSPACE_CONG = Miz3_inline.prove
 (`(:A) =_c (:A') /\ (:B) =_c (:B') ==> (:A->B) =_c (:A'->B')`,
  ("@binding:Library/card.ml:688:4:CARD_FUNSPACE_CONG:0", {miz|(:A) =_c (:A') /\ (:B) =_c (:B') ==> (:A->B) =_c (:A'->B') by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_FUNSPACE_LE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Misc lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let MUL_C_UNIV = Miz3_inline.prove
 (`(:A) *_c (:B) = (:A#B)`,
  ("@binding:Library/card.ml:696:4:MUL_C_UNIV:0", {miz|(:A) *_c (:B) = (:A#B) by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; mul_c; IN_ELIM_PAIR_THM; IN_UNIV];
|miz}));;

let CARD_FUNSPACE_CURRY = Miz3_inline.prove
 (`(:A->B->C) =_c (:A#B->C)`,
  ("@binding:Library/card.ml:700:4:CARD_FUNSPACE_CURRY:0", {miz|(:A->B->C) =_c (:A#B->C)
proof
  exists f g.
      (forall x. x IN (:A->B->C) ==> f x IN (:A#B->C) /\ g (f x) = x) /\
      (forall y. y IN (:A#B->C) ==> g y IN (:A->B->C) /\ f (g y) = y) [sufficient]
  proof
    take (\(f :A->B->C). \(x,y). f x y);
    take (\(g :A#B->C). \x y. g (x,y));
  qed by REWRITE_TAC [IN_UNIV; FUN_EQ_THM; FORALL_PAIR_THM];
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

let IN_CARD_ADD = Miz3_inline.prove
 (`(!x. INL(x) IN (s +_c t) <=> x IN s) /\
   (!y. INR(y) IN (s +_c t) <=> y IN t)`,
  ("@binding:Library/card.ml:708:4:IN_CARD_ADD:0", {miz|parameter s be ?155777->bool;
parameter t be ?155796->bool;
(forall x. INL x IN s +_c t <=> x IN s) /\
(forall y. INR y IN s +_c t <=> y IN t)
proof
  (forall x.
       (exists x'. x' IN s /\ (INL x :?155777+?155796) = INL x') \/
       (exists y.
            y IN t /\ (INL x :?155777+?155796) = (INR y :?155777+?155796)) <=>
       x IN s) /\
  (forall y.
       (exists x.
            x IN s /\ (INR y :?155777+?155796) = (INL x :?155777+?155796)) \/
       (exists y'. y' IN t /\ (INR y :?155777+?155796) = INR y') <=>
       y IN t) [sufficient] by (REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE] THEN MESON_TAC []);
qed by REWRITE_TAC [add_c; IN_UNION; IN_ELIM_THM], sufficient;
|miz}));;

let IN_CARD_MUL = Miz3_inline.prove
 (`!s t x y. (x,y) IN (s *_c t) <=> x IN s /\ y IN t`,
  ("@binding:Library/card.ml:714:4:IN_CARD_MUL:0", {miz|!(s:?155831->bool) (t:?155834->bool) x y. (x,y IN s *_c t <=> x IN s /\ y IN t) by (REWRITE_TAC [mul_c; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC []);
|miz}));;

let CARD_LE_SQUARE = Miz3_inline.prove
 (`!s:A->bool. s <=_c s *_c s`,
  ("@binding:Library/card.ml:718:4:CARD_LE_SQUARE:0", {miz|!(s:A->bool). (s <=_c s *_c s)
proof
  let s be A->bool;
  exists f.
      (forall x. x IN s ==> f x IN s *_c s) /\
      (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient]
  proof
    take (\(x :A). x,(@z. z IN s));
    forall x. x IN s ==> (@z. z IN s) IN s [sufficient2] by (CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN MESON_TAC []);
  qed by SIMP_TAC [IN_CARD_MUL; PAIR_EQ], sufficient2;
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_SQUARE_NUM = Miz3_inline.prove
 (`(UNIV:num->bool) *_c (UNIV:num->bool) =_c (UNIV:num->bool)`,
  ("@binding:Library/card.ml:724:4:CARD_SQUARE_NUM:0", {miz|(:num) *_c (:num) =_c (:num)
proof
  forall p1 p2 p1' p2'.
      (exists x y. p1,p2 = x,y) /\
      (exists x y. p1',p2' = x,y) /\
      NUMPAIR p1 p2 = NUMPAIR p1' p2'
      ==> p1,p2 = p1',p2' [sufficient4] by MESON_TAC [NUMPAIR_INJ];
  forall x y.
      (exists x' y. x = x',y) /\
      (exists x y'. y = x,y') /\
      (\(x,y). NUMPAIR x y) x = (\(x,y). NUMPAIR x y) y
      ==> x = y [sufficient3] by REWRITE_TAC [FORALL_PAIR_THM], sufficient4;
  exists (f :num#num->num).
      forall x y.
          (exists x' y. x = x',y) /\
          (exists x y'. y = x,y') /\
          (f :num#num->num) x = (f :num#num->num) y
          ==> x = y [sufficient2] by EXISTS_TAC `\(x,y). NUMPAIR x y`, sufficient3;
  (:num) *_c (:num) <=_c (:num) [sufficient] by REWRITE_TAC [le_c; IN_UNIV; mul_c; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_SQUARE], sufficient;
|miz}));;

let UNION_LE_ADD_C = Miz3_inline.prove
 (`!s t:A->bool. (s UNION t) <=_c s +_c t`,
  ("@binding:Library/card.ml:732:4:UNION_LE_ADD_C:0", {miz|!(s:A->bool) (t:A->bool).
    (s:A->bool) UNION (t:A->bool) <=_c (s:A->bool) +_c (t:A->bool) [1]
proof
  let s t be A->bool;
  (s:A->bool) UNION (t:A->bool) SUBSET
  (IMAGE:(A->A)->(A->bool)->A->bool) (\(x:A). (x:A)) (s:A->bool) UNION
  (IMAGE:(A->A)->(A->bool)->A->bool) (\(x:A). (x:A)) (t:A->bool) [2]
    by SET_TAC [];
  (s:A->bool) UNION (t:A->bool) SUBSET
  (IMAGE:(A+A->A)->(A+A->bool)->A->bool)
  (function (INL:A->A+A) (x:A) -> (x:A) | (INR:A->A+A) (x:A) -> (x:A))
  ((IMAGE:(A->A+A)->(A->bool)->A+A->bool) (INL:A->A+A) (s:A->bool)) UNION
  (IMAGE:(A+A->A)->(A+A->bool)->A->bool)
  (function (INL:A->A+A) (x:A) -> (x:A) | (INR:A->A+A) (x:A) -> (x:A))
  ((IMAGE:(A->A+A)->(A->bool)->A+A->bool) (INR:A->A+A) (t:A->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMAGE_o; o_DEF]),2;
  (s:A->bool) UNION (t:A->bool) SUBSET
  (IMAGE:(A+A->A)->(A+A->bool)->A->bool)
  (function (INL:A->A+A) (x:A) -> (x:A) | (INR:A->A+A) (x:A) -> (x:A))
  {(INL:A->A+A) (x:A) | (x:A) IN (s:A->bool)} UNION
  (IMAGE:(A+A->A)->(A+A->bool)->A->bool)
  (function (INL:A->A+A) (x:A) -> (x:A) | (INR:A->A+A) (x:A) -> (x:A))
  {(INR:A->A+A) (y:A) | (y:A) IN (t:A->bool)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE]),3;
  (s:A->bool) UNION (t:A->bool) SUBSET
  (IMAGE:(A+A->A)->(A+A->bool)->A->bool)
  (function (INL:A->A+A) (x:A) -> (x:A) | (INR:A->A+A) (x:A) -> (x:A))
  ((s:A->bool) +_c (t:A->bool)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [add_c; IMAGE_UNION]),4;
  ?(f:A+A->A).
      (s:A->bool) UNION (t:A->bool) SUBSET
      (IMAGE:(A+A->A)->(A+A->bool)->A->bool) (f:A+A->A)
      ((s:A->bool) +_c (t:A->bool)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "function INL x -> (x:A) | INR x -> x")),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_LE_IMAGE_GEN),6;
|miz}));;

let CARD_ADD_C = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> CARD(s +_c t) = CARD s + CARD t`,
  ("@binding:Library/card.ml:739:4:CARD_ADD_C:0", {miz|!(s:?156006->bool) (t:?156008->bool). (FINITE s /\ FINITE t ==> CARD (s +_c t) = CARD s + CARD t)
proof
  let s be ?156006->bool;
  let t be ?156008->bool;
  assume FINITE s /\ FINITE t [hyp];
  (CARD :(?156006+?156008->bool)->num) (IMAGE INL s) = CARD s [first]
  proof
    (forall x y.
         x IN s /\
         y IN s /\
         (INL :?156006->?156006+?156008) x =
         (INL :?156006->?156006+?156008) y
         ==> x = y) /\
    FINITE s [sufficient7] by ASM_SIMP_TAC [sum_INJECTIVE], hyp;
  qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient7;
  (CARD :(?156006+?156008->bool)->num) (IMAGE INR t) = CARD t [second]
  proof
    (forall x y.
         x IN t /\
         y IN t /\
         (INR :?156008->?156006+?156008) x =
         (INR :?156008->?156006+?156008) y
         ==> x = y) /\
    FINITE t [sufficient8] by ASM_SIMP_TAC [sum_INJECTIVE], hyp;
  qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient8;
  (CARD :(?156006+?156008->bool)->num) (IMAGE INL s) +
  (CARD :(?156006+?156008->bool)->num) (IMAGE INR t) =
  CARD s + CARD t [sufficient6] by BINOP_TAC, hyp, first, second;
  (CARD :(?156006+?156008->bool)->num) (IMAGE INL s UNION IMAGE INR t) =
  (CARD :(?156006+?156008->bool)->num) (IMAGE INL s) +
  (CARD :(?156006+?156008->bool)->num) (IMAGE INR t)
  ==> (CARD :(?156006+?156008->bool)->num)
      (IMAGE INL s UNION IMAGE INR t) =
      CARD s + CARD t [sufficient5] by DISCH_THEN SUBST1_TAC, hyp, sufficient6;
  ((forall x y. x IN s /\ y IN t ==> ~(INL x = INR y))
   ==> (CARD :(?156006+?156008->bool)->num)
       (IMAGE INL s UNION IMAGE INR t) =
       (CARD :(?156006+?156008->bool)->num) (IMAGE INL s) +
       (CARD :(?156006+?156008->bool)->num) (IMAGE INR t))
  ==> (CARD :(?156006+?156008->bool)->num)
      (IMAGE INL s UNION IMAGE INR t) =
      CARD s + CARD t [sufficient4] by REWRITE_TAC [sum_DISTINCT], sufficient5;
  (IMAGE INL s INTER IMAGE INR t = {}
   ==> (CARD :(?156006+?156008->bool)->num)
       (IMAGE INL s UNION IMAGE INR t) =
       (CARD :(?156006+?156008->bool)->num) (IMAGE INL s) +
       (CARD :(?156006+?156008->bool)->num) (IMAGE INR t))
  ==> (CARD :(?156006+?156008->bool)->num)
      (IMAGE INL s UNION IMAGE INR t) =
      CARD s + CARD t [sufficient3] by REWRITE_TAC
    [SET_RULE
       `IMAGE f s INTER IMAGE g t = {} <=>
                          !x y. x IN s /\ y IN t ==> ~(f x = g y)`], sufficient4;
  (FINITE {(INL x :?156006+?156008) | x IN s} /\
   FINITE {(INR y :?156006+?156008) | y IN t} /\
   {(INL x :?156006+?156008) | x IN s} INTER
   {(INR y :?156006+?156008) | y IN t} =
   {}
   ==> CARD
       ({(INL x :?156006+?156008) | x IN s} UNION
        {(INR y :?156006+?156008) | y IN t}) =
       CARD {(INL x :?156006+?156008) | x IN s} +
       CARD {(INR y :?156006+?156008) | y IN t})
  ==> CARD
      ({(INL x :?156006+?156008) | x IN s} UNION
       {(INR y :?156006+?156008) | y IN t}) =
      CARD s + CARD t [sufficient2] by ASM_SIMP_TAC [SIMPLE_IMAGE; FINITE_IMAGE], hyp, sufficient3;
  CARD ({INL x | x IN s} UNION {INR y | y IN t}) = CARD s + CARD t [sufficient] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) CARD_UNION)) lhand) snd), hyp, sufficient2;
qed by REWRITE_TAC [add_c], sufficient;
|miz}));;

let CARD_MUL_C = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> CARD(s *_c t) = CARD s * CARD t`,
  ("@binding:Library/card.ml:750:4:CARD_MUL_C:0", {miz|!(s:?156039->bool) (t:?156041->bool). (FINITE s /\ FINITE t ==> CARD (s *_c t) = CARD s * CARD t) by SIMP_TAC [mul_c; GSYM CROSS; CARD_CROSS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various "arithmetical" lemmas.                                            *)
(* ------------------------------------------------------------------------- *)

let CARD_ADD_SYM = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s +_c t =_c t +_c s`,
  ("@binding:Library/card.ml:758:4:CARD_ADD_SYM:0", {miz|!(s:A->bool) (t:B->bool).
    (s:A->bool) +_c (t:B->bool) =_c (t:B->bool) +_c (s:A->bool) [1]
proof
  !(t:B->bool) (s:A->bool).
      (s:A->bool) +_c (t:B->bool) =_c (t:B->bool) +_c (s:A->bool) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    !(h:A+B->B+A).
    (!(x:A). (h:A+B->B+A) ((INL:A->A+B) (x:A)) = (INR:A->B+A) (x:A)) /\
    (!(y:B). (h:A+B->B+A) ((INR:B->A+B) (y:B)) = (INL:B->B+A) (y:B))
    ==> (!(x:B).
             (x:B) IN (t:B->bool)
             ==> (?(x':B). (x':B) IN (t:B->bool) /\ (x':B) = (x:B)) /\
                 (!(x':B) (x'':B).
                      ((x':B) IN (t:B->bool) /\ (x':B) = (x:B)) /\
                      (x'':B) IN (t:B->bool) /\
                      (x'':B) = (x:B)
                      ==> (x':B) = (x'':B))) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (?(x':A). (x':A) IN (s:A->bool) /\ (x':A) = (x:A)) /\
                 (!(x':A) (x'':A).
                      ((x':A) IN (s:A->bool) /\ (x':A) = (x:A)) /\
                      (x'':A) IN (s:A->bool) /\
                      (x'':A) = (x:A)
                      ==> (x':A) = (x'':A))) [3] by MESON_TAC [];
    !(h:A+B->B+A).
        (!(x:A).
             (h:A+B->B+A) ((INL:A->A+B) (x:A)) = (INR:A->B+A) (x:A)) /\
        (!(y:B).
             (h:A+B->B+A) ((INR:B->A+B) (y:B)) = (INL:B->B+A) (y:B))
        ==> ((!(x:A).
                  (INL:A->A+B) (x:A) IN (s:A->bool) +_c (t:B->bool)
                  ==> (INR:A->B+A) (x:A) IN (t:B->bool) +_c (s:A->bool)) /\
             (!(x:B).
                  (INR:B->A+B) (x:B) IN (s:A->bool) +_c (t:B->bool)
                  ==> (INL:B->B+A) (x:B) IN (t:B->bool) +_c (s:A->bool))) /\
            (!(x:B).
                 (INL:B->B+A) (x:B) IN (t:B->bool) +_c (s:A->bool)
                 ==> ((?(x':A).
                           (INL:A->A+B) (x':A) IN
                           (s:A->bool) +_c (t:B->bool) /\
                           (INR:A->B+A) (x':A) = (INL:B->B+A) (x:B)) \/
                      (?(x':B).
                           (INR:B->A+B) (x':B) IN
                           (s:A->bool) +_c (t:B->bool) /\
                           (INL:B->B+A) (x':B) = (INL:B->B+A) (x:B))) /\
                     (!(x':A).
                          (!(x'':A).
                               ((INL:A->A+B) (x':A) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INR:A->B+A) (x':A) =
                                (INL:B->B+A) (x:B)) /\
                               (INL:A->A+B) (x'':A) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INR:A->B+A) (x'':A) =
                               (INL:B->B+A) (x:B)
                               ==> (INL:A->A+B) (x':A) =
                                   (INL:A->A+B) (x'':A)) /\
                          (!(x'':B).
                               ((INL:A->A+B) (x':A) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INR:A->B+A) (x':A) =
                                (INL:B->B+A) (x:B)) /\
                               (INR:B->A+B) (x'':B) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INL:B->B+A) (x'':B) =
                               (INL:B->B+A) (x:B)
                               ==> (INL:A->A+B) (x':A) =
                                   (INR:B->A+B) (x'':B))) /\
                     (!(x':B).
                          (!(x'':A).
                               ((INR:B->A+B) (x':B) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INL:B->B+A) (x':B) =
                                (INL:B->B+A) (x:B)) /\
                               (INL:A->A+B) (x'':A) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INR:A->B+A) (x'':A) =
                               (INL:B->B+A) (x:B)
                               ==> (INR:B->A+B) (x':B) =
                                   (INL:A->A+B) (x'':A)) /\
                          (!(x'':B).
                               ((INR:B->A+B) (x':B) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INL:B->B+A) (x':B) =
                                (INL:B->B+A) (x:B)) /\
                               (INR:B->A+B) (x'':B) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INL:B->B+A) (x'':B) =
                               (INL:B->B+A) (x:B)
                               ==> (INR:B->A+B) (x':B) =
                                   (INR:B->A+B) (x'':B)))) /\
            (!(x:A).
                 (INR:A->B+A) (x:A) IN (t:B->bool) +_c (s:A->bool)
                 ==> ((?(x':A).
                           (INL:A->A+B) (x':A) IN
                           (s:A->bool) +_c (t:B->bool) /\
                           (INR:A->B+A) (x':A) = (INR:A->B+A) (x:A)) \/
                      (?(x':B).
                           (INR:B->A+B) (x':B) IN
                           (s:A->bool) +_c (t:B->bool) /\
                           (INL:B->B+A) (x':B) = (INR:A->B+A) (x:A))) /\
                     (!(x':A).
                          (!(x'':A).
                               ((INL:A->A+B) (x':A) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INR:A->B+A) (x':A) =
                                (INR:A->B+A) (x:A)) /\
                               (INL:A->A+B) (x'':A) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INR:A->B+A) (x'':A) =
                               (INR:A->B+A) (x:A)
                               ==> (INL:A->A+B) (x':A) =
                                   (INL:A->A+B) (x'':A)) /\
                          (!(x'':B).
                               ((INL:A->A+B) (x':A) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INR:A->B+A) (x':A) =
                                (INR:A->B+A) (x:A)) /\
                               (INR:B->A+B) (x'':B) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INL:B->B+A) (x'':B) =
                               (INR:A->B+A) (x:A)
                               ==> (INL:A->A+B) (x':A) =
                                   (INR:B->A+B) (x'':B))) /\
                     (!(x':B).
                          (!(x'':A).
                               ((INR:B->A+B) (x':B) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INL:B->B+A) (x':B) =
                                (INR:A->B+A) (x:A)) /\
                               (INL:A->A+B) (x'':A) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INR:A->B+A) (x'':A) =
                               (INR:A->B+A) (x:A)
                               ==> (INR:B->A+B) (x':B) =
                                   (INL:A->A+B) (x'':A)) /\
                          (!(x'':B).
                               ((INR:B->A+B) (x':B) IN
                                (s:A->bool) +_c (t:B->bool) /\
                                (INL:B->B+A) (x':B) =
                                (INR:A->B+A) (x:A)) /\
                               (INR:B->A+B) (x'':B) IN
                               (s:A->bool) +_c (t:B->bool) /\
                               (INL:B->B+A) (x'':B) =
                               (INR:A->B+A) (x:A)
                               ==> (INR:B->A+B) (x':B) =
                                   (INR:B->A+B) (x'':B)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE; IN_CARD_ADD]),3;
    !(h:A+B->B+A).
        (!(x:A).
             (h:A+B->B+A) ((INL:A->A+B) (x:A)) = (INR:A->B+A) (x:A)) /\
        (!(y:B).
             (h:A+B->B+A) ((INR:B->A+B) (y:B)) = (INL:B->B+A) (y:B))
        ==> (!(x:A+B).
                 (x:A+B) IN (s:A->bool) +_c (t:B->bool)
                 ==> (h:A+B->B+A) (x:A+B) IN
                     (t:B->bool) +_c (s:A->bool)) /\
            (!(y:B+A).
                 (y:B+A) IN (t:B->bool) +_c (s:A->bool)
                 ==> (?!(x:A+B).
                          (x:A+B) IN (s:A->bool) +_c (t:B->bool) /\
                          (h:A+B->B+A) (x:A+B) = (y:B+A))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_SUM_THM; EXISTS_SUM_THM; EXISTS_UNIQUE_THM]),4;
    (?(h:A+B->B+A).
         (!(x:A).
              (h:A+B->B+A) ((INL:A->A+B) (x:A)) = (INR:A->B+A) (x:A)) /\
         (!(y:B).
              (h:A+B->B+A) ((INR:B->A+B) (y:B)) = (INL:B->B+A) (y:B)))
    ==> (?(f:A+B->B+A).
             (!(x:A+B).
                  (x:A+B) IN (s:A->bool) +_c (t:B->bool)
                  ==> (f:A+B->B+A) (x:A+B) IN
                      (t:B->bool) +_c (s:A->bool)) /\
             (!(y:B+A).
                  (y:B+A) IN (t:B->bool) +_c (s:A->bool)
                  ==> (?!(x:A+B).
                           (x:A+B) IN (s:A->bool) +_c (t:B->bool) /\
                           (f:A+B->B+A) (x:A+B) = (y:B+A)))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),5;
    ?(f:A+B->B+A).
        (!(x:A+B).
             (x:A+B) IN (s:A->bool) +_c (t:B->bool)
             ==> (f:A+B->B+A) (x:A+B) IN (t:B->bool) +_c (s:A->bool)) /\
        (!(y:B+A).
             (y:B+A) IN (t:B->bool) +_c (s:A->bool)
             ==> (?!(x:A+B).
                      (x:A+B) IN (s:A->bool) +_c (t:B->bool) /\
                      (f:A+B->B+A) (x:A+B) = (y:B+A))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (prove_recursive_functions_exist sum_RECURSION
     (parse_term
        "(!x. (h:A+B->B+A) (INL x) = INR x) /\\ (!y. h(INR y) = INL y)"))),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [eq_c]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_ADD_ASSOC = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool. s +_c (t +_c u) =_c (s +_c t) +_c u`,
  ("@binding:Library/card.ml:767:4:CARD_ADD_ASSOC:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s +_c t +_c u =_c (s +_c t) +_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [sufficient2]
    let i be B+C->(A+B)+C;
    assume (forall u. i (INL u) = INL (INR u)) /\ (forall v. i (INR v) = INR v) [hyp];
    thus exists f.
        (forall x. x IN s +_c t +_c u ==> f x IN (s +_c t) +_c u) /\
        (forall y.
             y IN (s +_c t) +_c u
             ==> (existsunique x. x IN s +_c t +_c u /\ f x = y))
    proof
      forall h.
          (forall x. h (INL x) = INL (INL x)) /\ (forall z. h (INR z) = i z)
          ==> (forall x. x IN s +_c t +_c u ==> h x IN (s +_c t) +_c u) /\
              (forall y.
                   y IN (s +_c t) +_c u
                   ==> (existsunique x. x IN s +_c t +_c u /\ h x = y)) [sufficient4]
      proof
        let h be A+B+C->(A+B)+C;
        assume (forall x. h (INL x) = INL (INL x)) /\ (forall z. h (INR z) = i z) [hyp2];
        ((forall x.
              x IN s
              ==> (exists x'. x' IN s /\ x' = x) /\
                  (forall x' x''.
                       (x' IN s /\ x' = x) /\ x'' IN s /\ x'' = x ==> x' = x'')) /\
         (forall x.
              x IN t
              ==> (exists x'. x' IN t /\ x' = x) /\
                  (forall x' x''.
                       (x' IN t /\ x' = x) /\ x'' IN t /\ x'' = x ==> x' = x''))) /\
        (forall x.
             x IN u
             ==> (exists x'. x' IN u /\ x' = x) /\
                 (forall x' x''.
                      (x' IN u /\ x' = x) /\ x'' IN u /\ x'' = x ==> x' = x'')) [sufficient5] by MESON_TAC [], hyp, hyp2;
      qed by ASM_REWRITE_TAC
        [FORALL_SUM_THM;
        EXISTS_SUM_THM;
        EXISTS_UNIQUE_THM;
        sum_DISTINCT;
        sum_INJECTIVE;
        IN_CARD_ADD], hyp, hyp2, sufficient5;
      (exists h.
           (forall x. h (INL x) = INL (INL x)) /\ (forall z. h (INR z) = i z))
      ==> (exists f.
               (forall x. x IN s +_c t +_c u ==> f x IN (s +_c t) +_c u) /\
               (forall y.
                    y IN (s +_c t) +_c u
                    ==> (existsunique x. x IN s +_c t +_c u /\ f x = y))) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by MP_TAC
      (prove_recursive_functions_exist sum_RECURSION
         `(!x. (h:A+B+C->(A+B)+C) (INL x) = INL(INL x)) /\
         (!z. h(INR z) = i(z))`), hyp, sufficient3;
  end;
  exists f.
      (forall x. x IN s +_c t +_c u ==> f x IN (s +_c t) +_c u) /\
      (forall y.
           y IN (s +_c t) +_c u
           ==> (existsunique x. x IN s +_c t +_c u /\ f x = y)) [sufficient] by CHOOSE_TAC
    (prove_recursive_functions_exist sum_RECURSION
       `(!u. (i:B+C->(A+B)+C) (INL u) = INL(INR u)) /\
       (!v. i(INR v) = INR v)`), sufficient2;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let CARD_MUL_SYM = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s *_c t =_c t *_c s`,
  ("@binding:Library/card.ml:781:4:CARD_MUL_SYM:0", {miz|!(s:A->bool) (t:B->bool). (s *_c t =_c t *_c s)
proof
  let s be A->bool;
  let t be B->bool;
  forall h.
      (forall x y. h (x,y) = y,x)
      ==> (forall x. x IN s *_c t ==> h x IN t *_c s) /\
          (forall y.
               y IN t *_c s ==> (existsunique x. x IN s *_c t /\ h x = y)) [sufficient3]
  proof
    let h be A#B->B#A;
    assume forall x y. h (x,y) = y,x [hyp];
    (forall p1 p2. p1,p2 IN s *_c t ==> h (p1,p2) IN t *_c s) /\
    (forall p1 p2.
         p1,p2 IN t *_c s
         ==> (exists p1' p2'. p1',p2' IN s *_c t /\ h (p1',p2') = p1,p2) /\
             (forall p1' p2' p1'' p2''.
                  (p1',p2' IN s *_c t /\ h (p1',p2') = p1,p2) /\
                  p1'',p2'' IN s *_c t /\
                  h (p1'',p2'') = p1,p2
                  ==> p1',p2' = p1'',p2'')) [sufficient4] by (ASM_REWRITE_TAC [FORALL_PAIR_THM; IN_CARD_MUL; PAIR_EQ] THEN MESON_TAC []), hyp;
  qed by REWRITE_TAC [EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM], sufficient4;
  (?(h :A#B->B#A). forall x y. h (x,y) = y,x)
  ==> (exists f.
           (forall x. x IN s *_c t ==> f x IN t *_c s) /\
           (forall y.
                y IN t *_c s
                ==> (existsunique x. x IN s *_c t /\ f x = y))) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
  exists f.
      (forall x. x IN s *_c t ==> f x IN t *_c s) /\
      (forall y.
           y IN t *_c s ==> (existsunique x. x IN s *_c t /\ f x = y)) [sufficient] by MP_TAC
    (prove_recursive_functions_exist pair_RECURSION
       `(!x:A y:B. h(x,y) = (y,x))`), sufficient2;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let CARD_MUL_ASSOC = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool. s *_c (t *_c u) =_c (s *_c t) *_c u`,
  ("@binding:Library/card.ml:791:4:CARD_MUL_ASSOC:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s *_c t *_c u =_c (s *_c t) *_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [sufficient2]
    let i be A->B#C->(A#B)#C;
    assume forall x y z. i x (y,z) = (x,y),z [hyp];
    thus exists f.
        (forall x. x IN s *_c t *_c u ==> f x IN (s *_c t) *_c u) /\
        (forall y.
             y IN (s *_c t) *_c u
             ==> (existsunique x. x IN s *_c t *_c u /\ f x = y))
    proof
      forall h.
          (forall x p. h (x,p) = i x p)
          ==> (forall x. x IN s *_c t *_c u ==> h x IN (s *_c t) *_c u) /\
              (forall y.
                   y IN (s *_c t) *_c u
                   ==> (existsunique x. x IN s *_c t *_c u /\ h x = y)) [sufficient4]
      proof
        let h be A#B#C->(A#B)#C;
        assume forall x p. h (x,p) = i x p [hyp2];
        (forall p1 p1' p2.
             p1,p1',p2 IN s *_c t *_c u ==> h (p1,p1',p2) IN (s *_c t) *_c u) /\
        (forall p1 p2 p2'.
             (p1,p2),p2' IN (s *_c t) *_c u
             ==> (exists p1' p1'' p2''.
                      p1',p1'',p2'' IN s *_c t *_c u /\
                      h (p1',p1'',p2'') = (p1,p2),p2') /\
                 (forall p1' p1'' p2'' p1''' p1'''' p2'''.
                      (p1',p1'',p2'' IN s *_c t *_c u /\
                       h (p1',p1'',p2'') = (p1,p2),p2') /\
                      p1''',p1'''',p2''' IN s *_c t *_c u /\
                      h (p1''',p1'''',p2''') = (p1,p2),p2'
                      ==> p1',p1'',p2'' = p1''',p1'''',p2''')) [sufficient5] by (ASM_REWRITE_TAC [FORALL_PAIR_THM; IN_CARD_MUL; PAIR_EQ] THEN MESON_TAC []), hyp, hyp2;
      qed by REWRITE_TAC [EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM], sufficient5;
      (exists h. forall x p. h (x,p) = i x p)
      ==> (exists f.
               (forall x. x IN s *_c t *_c u ==> f x IN (s *_c t) *_c u) /\
               (forall y.
                    y IN (s *_c t) *_c u
                    ==> (existsunique x. x IN s *_c t *_c u /\ f x = y))) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by MP_TAC
      (prove_recursive_functions_exist pair_RECURSION
         `(!x p. (h:A#B#C->(A#B)#C) (x,p) = i x p)`), hyp, sufficient3;
  end;
  exists f.
      (forall x. x IN s *_c t *_c u ==> f x IN (s *_c t) *_c u) /\
      (forall y.
           y IN (s *_c t) *_c u
           ==> (existsunique x. x IN s *_c t *_c u /\ f x = y)) [sufficient] by CHOOSE_TAC
    (prove_recursive_functions_exist pair_RECURSION
       `(!x y z. (i:A->B#C->(A#B)#C) x (y,z) = (x,y),z)`), sufficient2;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let CARD_LDISTRIB = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        s *_c (t +_c u) =_c (s *_c t) +_c (s *_c u)`,
  ("@binding:Library/card.ml:803:4:CARD_LDISTRIB:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (s *_c (t +_c u) =_c s *_c t +_c s *_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [sufficient2]
    let i be A->B+C->A#B+A#C;
    assume (forall x y. i x (INL y) = INL (x,y)) /\
    (forall x z. i x (INR z) = INR (x,z)) [hyp];
    thus exists f.
        (forall x. x IN s *_c (t +_c u) ==> f x IN s *_c t +_c s *_c u) /\
        (forall y.
             y IN s *_c t +_c s *_c u
             ==> (existsunique x. x IN s *_c (t +_c u) /\ f x = y))
    proof
      forall h.
          (forall x s. h (x,s) = i x s)
          ==> (forall x. x IN s *_c (t +_c u) ==> h x IN s *_c t +_c s *_c u) /\
              (forall y.
                   y IN s *_c t +_c s *_c u
                   ==> (existsunique x. x IN s *_c (t +_c u) /\ h x = y)) [sufficient4]
      proof
        let h be A#(B+C)->A#B+A#C;
        assume forall x s. h (x,s) = i x s [hyp2];
        (forall p1 p2.
             p1 IN s /\ p2 IN t
             ==> (exists p1' x. (p1' IN s /\ x IN t) /\ p1' = p1 /\ x = p2) /\
                 (forall p1' x p1'' x'.
                      ((p1' IN s /\ x IN t) /\ p1' = p1 /\ x = p2) /\
                      (p1'' IN s /\ x' IN t) /\
                      p1'' = p1 /\
                      x' = p2
                      ==> p1' = p1'' /\ x = x')) /\
        (forall p1 p2.
             p1 IN s /\ p2 IN u
             ==> (exists p1' x. (p1' IN s /\ x IN u) /\ p1' = p1 /\ x = p2) /\
                 (forall p1' x p1'' x'.
                      ((p1' IN s /\ x IN u) /\ p1' = p1 /\ x = p2) /\
                      (p1'' IN s /\ x' IN u) /\
                      p1'' = p1 /\
                      x' = p2
                      ==> p1' = p1'' /\ x = x')) [sufficient5] by MESON_TAC [], hyp, hyp2;
      qed by ASM_REWRITE_TAC
        [EXISTS_UNIQUE_THM;
        FORALL_PAIR_THM;
        EXISTS_PAIR_THM;
        FORALL_SUM_THM;
        EXISTS_SUM_THM;
        PAIR_EQ;
        IN_CARD_MUL;
        sum_DISTINCT;
        sum_INJECTIVE;
        IN_CARD_ADD], hyp, hyp2, sufficient5;
      (exists h. forall x s. h (x,s) = i x s)
      ==> (exists f.
               (forall x.
                    x IN s *_c (t +_c u) ==> f x IN s *_c t +_c s *_c u) /\
               (forall y.
                    y IN s *_c t +_c s *_c u
                    ==> (existsunique x. x IN s *_c (t +_c u) /\ f x = y))) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by MP_TAC
      (prove_recursive_functions_exist pair_RECURSION
         `(!x s. (h:A#(B+C)->(A#B)+(A#C)) (x,s) = i x s)`), hyp, sufficient3;
  end;
  exists f.
      (forall x. x IN s *_c (t +_c u) ==> f x IN s *_c t +_c s *_c u) /\
      (forall y.
           y IN s *_c t +_c s *_c u
           ==> (existsunique x. x IN s *_c (t +_c u) /\ f x = y)) [sufficient] by CHOOSE_TAC
    (prove_recursive_functions_exist sum_RECURSION
       `(!x y. (i:A->(B+C)->A#B+A#C) x (INL y) = INL(x,y)) /\
       (!x z. (i:A->(B+C)->A#B+A#C) x (INR z) = INR(x,z))`), sufficient2;
qed by REWRITE_TAC [eq_c], sufficient;
|miz}));;

let CARD_RDISTRIB = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        (s +_c t) *_c u =_c (s *_c u) +_c (t *_c u)`,
  ("@binding:Library/card.ml:818:4:CARD_RDISTRIB:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((s +_c t) *_c u =_c s *_c u +_c t *_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  u *_c s =_c s *_c u /\ u *_c t =_c t *_c u [sufficient5] by REWRITE_TAC [CARD_MUL_SYM];
  u *_c s +_c u *_c t =_c s *_c u +_c t *_c u [sufficient4] by MATCH_MP_TAC CARD_ADD_CONG, sufficient5;
  u *_c (s +_c t) =_c u *_c s +_c u *_c t /\
  u *_c s +_c u *_c t =_c s *_c u +_c t *_c u [sufficient3] by REWRITE_TAC [CARD_LDISTRIB], sufficient4;
  u *_c (s +_c t) =_c s *_c u +_c t *_c u [sufficient2] by TRANS_TAC CARD_EQ_TRANS
    `(u:C->bool) *_c (s:A->bool) +_c (u:C->bool) *_c (t:B->bool)`, sufficient3;
  (s +_c t) *_c u =_c u *_c (s +_c t) /\
  u *_c (s +_c t) =_c s *_c u +_c t *_c u [sufficient] by REWRITE_TAC [CARD_MUL_SYM], sufficient2;
qed by TRANS_TAC CARD_EQ_TRANS
  `(u:C->bool) *_c ((s:A->bool) +_c (t:B->bool))`, sufficient;
|miz}));;

let CARD_LE_ADDR = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c s +_c t`,
  ("@binding:Library/card.ml:830:4:CARD_LE_ADDR:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c s +_c t)
proof
  let s be A->bool;
  let t be B->bool;
  exists f.
      (forall x. x IN s ==> f x IN s +_c t) /\
      (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient]
  proof
    take (INL :A->A+B);
  qed by SIMP_TAC [IN_CARD_ADD; sum_INJECTIVE];
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_LE_ADDL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. t <=_c s +_c t`,
  ("@binding:Library/card.ml:835:4:CARD_LE_ADDL:0", {miz|!(s:A->bool) (t:B->bool). (t <=_c s +_c t)
proof
  let s be A->bool;
  let t be B->bool;
  exists f.
      (forall x. x IN t ==> f x IN s +_c t) /\
      (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y) [sufficient]
  proof
    take (INR :B->A+B);
  qed by SIMP_TAC [IN_CARD_ADD; sum_INJECTIVE];
qed by REWRITE_TAC [le_c], sufficient;
|miz}));;

let CARD_MUL_LID = Miz3_inline.prove
 (`!(a:A) (t:B->bool). {a} *_c t =_c t`,
  ("@binding:Library/card.ml:840:4:CARD_MUL_LID:0", {miz|!(a:A) (t:B->bool). ({a} *_c t =_c t)
proof
  let a be A;
  let t be B->bool;
  exists f g.
      (forall x. x IN {a} *_c t ==> f x IN t /\ g (f x) = x) /\
      (forall y. y IN t ==> g y IN {a} *_c t /\ f (g y) = y) [sufficient]
  proof
    take (SND :A#B->B);
    take (\(b :B). a,b);
    (forall p1 p2. p1 IN {a} /\ p2 IN t ==> p2 IN t /\ a,p2 = p1,p2) /\
    (forall y. y IN t ==> a IN {a} /\ y IN t) [sufficient2] by (REWRITE_TAC [IN_SING; PAIR_EQ] THEN SET_TAC []);
  qed by REWRITE_TAC [mul_c; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient2;
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

let CARD_MUL_RID = Miz3_inline.prove
 (`!(s:A->bool) (b:B). s *_c {b} =_c s`,
  ("@binding:Library/card.ml:847:4:CARD_MUL_RID:0", {miz|!(s:A->bool) (b:B). (s *_c {b} =_c s)
proof
  let s be A->bool;
  let b be B;
  exists f g.
      (forall x. x IN s *_c {b} ==> f x IN s /\ g (f x) = x) /\
      (forall y. y IN s ==> g y IN s *_c {b} /\ f (g y) = y) [sufficient]
  proof
    take (FST :A#B->A);
    take (\(a :A). a,b);
    (forall p1 p2. p1 IN s /\ p2 IN {b} ==> p1 IN s /\ p1,b = p1,p2) /\
    (forall y. y IN s ==> y IN s /\ b IN {b}) [sufficient2] by (REWRITE_TAC [IN_SING; PAIR_EQ] THEN SET_TAC []);
  qed by REWRITE_TAC [mul_c; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient2;
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A rather special lemma but temporarily useful.                            *)
(* ------------------------------------------------------------------------- *)

let CARD_ADD_LE_MUL_INFINITE = Miz3_inline.prove
 (`!s:A->bool. INFINITE s ==> s +_c s <=_c s *_c s`,
  ("@binding:Library/card.ml:858:4:CARD_ADD_LE_MUL_INFINITE:0", {miz|!(s:A->bool). (INFINITE s ==> s +_c s <=_c s *_c s)
proof
  let s be A->bool;
  now [sufficient2]
    let f be num->A;
    assume forall x. f x IN s [hyp];
    assume forall x y. f x = f y ==> x = y [hyp2];
    thus exists f.
        (forall x. x IN s +_c s ==> f x IN s *_c s) /\
        (forall x y. x IN s +_c s /\ y IN s +_c s /\ f x = f y ==> x = y)
    proof
      forall h.
          (forall x. h (INL x) = f 0,x) /\ (forall x. h (INR x) = f 1,x)
          ==> (forall x. x IN s +_c s ==> h x IN s *_c s) /\
              (forall x y.
                   x IN s +_c s /\ y IN s +_c s /\ h x = h y ==> x = y) [sufficient4]
      proof
        let h be A+A->A#A;
        assume (forall x. h (INL x) = f 0,x) /\ (forall x. h (INR x) = f 1,x) [hyp3];
        now [branch]
          let a a' be A;
          assume a IN s [hyp4];
          assume a' IN s [hyp5];
          assume a = a' [hyp6];
          thus (INL :A->A+A) a = (INL :A->A+A) a' by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
        end;
        now [branch2]
          let a a' be A;
          assume a IN s [hyp7];
          assume a' IN s [hyp8];
          assume f 0 = f 1 [hyp9];
          assume a = a' [hyp10];
          thus INL a = INR a' by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_REDUCE_CONV `1 = 0`]), hyp, hyp2, hyp3, hyp7, hyp8, hyp9, hyp10;
        end;
        now [branch3]
          let a a' be A;
          assume a IN s [hyp11];
          assume a' IN s [hyp12];
          assume f 1 = f 0 [hyp13];
          assume a = a' [hyp14];
          thus INR a = INL a' by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_REDUCE_CONV `1 = 0`]), hyp, hyp2, hyp3, hyp11, hyp12, hyp13, hyp14;
        end;
        now [branch4]
          let a a' be A;
          assume a IN s [hyp15];
          assume a' IN s [hyp16];
          assume a = a' [hyp17];
          thus (INR :A->A+A) a = (INR :A->A+A) a' by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp15, hyp16, hyp17;
        end;
      qed by REPEAT
        (orelse_
           (then_ (MATCH_MP_TAC sum_INDUCT)
              (ASM_REWRITE_TAC [IN_CARD_ADD; IN_CARD_MUL; PAIR_EQ])) STRIP_TAC), hyp, hyp2, hyp3, branch, branch2, branch3, branch4;
      (?(h :A+A->A#A).
       (forall x. h (INL x) = f 0,x) /\ (forall x. h (INR x) = f 1,x))
      ==> (exists f.
               (forall x. x IN s +_c s ==> f x IN s *_c s) /\
               (forall x y.
                    x IN s +_c s /\ y IN s +_c s /\ f x = f y ==> x = y)) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by MP_TAC
      (prove_recursive_functions_exist sum_RECURSION
         `(!x. h(INL x) = (f(0),x):A#A) /\ (!x. h(INR x) = (f(1),x))`), hyp, hyp2, sufficient3;
  end;
  (?(f :num->A).
   (forall x. f x IN s) /\ (forall x y. f x = f y ==> x = y))
  ==> (exists f.
           (forall x. x IN s +_c s ==> f x IN s *_c s) /\
           (forall x y.
                x IN s +_c s /\ y IN s +_c s /\ f x = f y ==> x = y)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [INFINITE_CARD_LE; le_c; IN_UNIV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relate cardinal addition to the simple union operation.                   *)
(* ------------------------------------------------------------------------- *)

let CARD_DISJOINT_UNION = Miz3_inline.prove
 (`!s:A->bool t. (s INTER t = {}) ==> (s UNION t =_c s +_c t)`,
  ("@binding:Library/card.ml:875:4:CARD_DISJOINT_UNION:0", {miz|!(s:A->bool) t. (s INTER t = {} ==> s UNION t =_c s +_c t)
proof
  let s t be A->bool;
  (forall x. ~(x IN s /\ x IN t)) ==> s UNION t =_c s +_c t [sufficient]
  proof
    assume forall x. ~(x IN s /\ x IN t) [hyp];
    exists f.
        (forall x. x IN s \/ x IN t ==> f x IN s +_c t) /\
        (forall y.
             y IN s +_c t
             ==> (existsunique x. (x IN s \/ x IN t) /\ f x = y)) [sufficient2]
    proof
      take \x. if x IN s then INL x else INR x;
      (forall x.
           x IN s /\ (x IN s \/ x IN t ==> (INL :A->A+A) x IN s +_c t) \/
           ~(x IN s) /\ (x IN s \/ x IN t ==> (INR :A->A+A) x IN s +_c t)) /\
      (forall x.
           x IN s
           ==> (existsunique x'.
                    x' IN s /\
                    (x' IN s \/ x' IN t) /\
                    (INL :A->A+A) x' = (INL :A->A+A) x \/
                    ~(x' IN s) /\
                    (x' IN s \/ x' IN t) /\
                    (INR :A->A+A) x' = (INL :A->A+A) x)) /\
      (forall x.
           x IN t
           ==> (existsunique x'.
                    x' IN s /\
                    (x' IN s \/ x' IN t) /\
                    (INL :A->A+A) x' = (INR :A->A+A) x \/
                    ~(x' IN s) /\
                    (x' IN s \/ x' IN t) /\
                    (INR :A->A+A) x' = (INR :A->A+A) x)) [sufficient5] by (REWRITE_TAC [sum_DISTINCT; sum_INJECTIVE; IN_CARD_ADD] THEN ASM_MESON_TAC []), hyp;
      (forall x.
           if x IN s
           then x IN s \/ x IN t ==> (INL x :A+A) IN s +_c t
           else x IN s \/ x IN t ==> (INR x :A+A) IN s +_c t) /\
      (forall x.
           x IN s
           ==> (existsunique x'.
                    if x' IN s
                    then (x' IN s \/ x' IN t) /\ INL x' = (INL x :A+A)
                    else (x' IN s \/ x' IN t) /\ INR x' = (INL x :A+A))) /\
      (forall x.
           x IN t
           ==> (existsunique x'.
                    if x' IN s
                    then (x' IN s \/ x' IN t) /\ INL x' = (INR x :A+A)
                    else (x' IN s \/ x' IN t) /\ INR x' = (INR x :A+A))) [sufficient4] by REWRITE_TAC
        [TAUT `(if b then x else y) <=> b /\ x \/ ~b /\ y`], sufficient5;
      (forall x.
           x IN s \/ x IN t ==> (if x IN s then INL x else INR x) IN s +_c t) /\
      (forall x.
           x IN s
           ==> (existsunique x'.
                    (x' IN s \/ x' IN t) /\
                    (if x' IN s then INL x' else INR x') = INL x)) /\
      (forall x.
           x IN t
           ==> (existsunique x'.
                    (x' IN s \/ x' IN t) /\
                    (if x' IN s then INL x' else INR x') = INR x)) [sufficient3] by REWRITE_TAC [COND_RAND; COND_RATOR], sufficient4;
    qed by REWRITE_TAC [FORALL_SUM_THM; IN_CARD_ADD], sufficient3;
  qed by REWRITE_TAC [eq_c; IN_UNION], sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY], sufficient;
|miz}));;

let CARD_LE_EXISTS = Miz3_inline.prove
 (`!s:A->bool t:B->bool. s <=_c t <=> ?u:B->bool. t =_c s +_c u`,
  ("@binding:Library/card.ml:886:4:CARD_LE_EXISTS:0", {miz|(!(s :A->bool).
 (!(t :B->bool). (s <=_c t) = (?(u :B->bool). t =_c s +_c u))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool). (s <=_c t) = (?(u :B->bool). t =_c s +_c u))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    s <=_c t ==> (?(u :B->bool). t =_c s +_c u) [3]
    proof
      assume s <=_c t [4];
      !f.
          (!x. x IN s ==> f x IN t) /\
          (!x y. x IN s /\ y IN s ==> (f x = f y) = x = y)
          ==> (?(u :B->bool). t =_c s +_c u) [5]
      proof
        let f be A->B;
        (!x y. x IN s /\ y IN s ==> (f x = f y) = x = y)
        ==> (!x. x IN s ==> f x IN t)
        ==> (?(u :B->bool). t =_c s +_c u) [6]
        proof
          assume !x y. x IN s /\ y IN s ==> (f x = f y) = x = y [7];
          assume !x. x IN s ==> f x IN t [8];
          t = IMAGE f s UNION t DIFF IMAGE f s [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
          t =_c IMAGE f s UNION t DIFF IMAGE f s [10]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_EQ_REFL_IMP),8,7,9;
          IMAGE f s INTER (t DIFF IMAGE f s) = {} [11]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
          !x y. x IN s /\ y IN s /\ f x = f y ==> x = y [12]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
          IMAGE f s =_c s [13]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMAGE),8,7,12;
          IMAGE f s =_c s /\ t DIFF IMAGE f s =_c t DIFF IMAGE f s [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_EQ_REFL]),8,7,13;
          IMAGE f s +_c t DIFF IMAGE f s =_c s +_c t DIFF IMAGE f s [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_ADD_CONG),8,7,14;
          IMAGE f s UNION t DIFF IMAGE f s =_c
          IMAGE f s +_c t DIFF IMAGE f s
          ==> IMAGE f s UNION t DIFF IMAGE f s =_c
              s +_c t DIFF IMAGE f s [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS)),8,7,15;
          (IMAGE f s INTER (t DIFF IMAGE f s) = {}
           ==> IMAGE f s UNION t DIFF IMAGE f s =_c
               IMAGE f s +_c t DIFF IMAGE f s)
          ==> IMAGE f s UNION t DIFF IMAGE f s =_c
              s +_c t DIFF IMAGE f s [17]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),8,7,11,16;
          IMAGE f s UNION t DIFF IMAGE f s =_c s +_c t DIFF IMAGE f s [18] by MIZ3_HOL_BRANCHES [""; ""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) CARD_DISJOINT_UNION))
        lhand) snd)),8,7,17;
          t =_c IMAGE f s UNION t DIFF IMAGE f s /\
          IMAGE f s UNION t DIFF IMAGE f s =_c s +_c t DIFF IMAGE f s [19]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,7,10,18;
          t =_c s +_c t DIFF IMAGE f s [20] by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_EQ_TRANS
  (parse_term "(IMAGE (f:A->B) s) UNION (t DIFF IMAGE f s)")),8,7,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "t DIFF IMAGE (f:A->B) s")),8,7,20;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
      (?f.
           (!x. x IN s ==> f x IN t) /\
           (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
      ==> (?(u :B->bool). t =_c s +_c u) [21]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INJECTIVE_ON_ALT; LEFT_IMP_EXISTS_THM]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [le_c]))),4,21;
    (!(u :B->bool). t =_c s +_c u ==> s <=_c t) [22]
    proof
      let u be B->bool;
      assume t =_c s +_c u [23];
      s +_c u =_c t [24]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),23,23;
      s +_c u <=_c t [25]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),23,24;
      s <=_c s +_c u /\ s +_c u <=_c t [26]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_LE_ADDR]),23,25;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(s:A->bool) +_c (u:B->bool)")),23,26;
    (?(u :B->bool). t =_c s +_c u) ==> s <=_c t [27]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),22;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_LT_IMP_SUC_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool a:C. s <_c t ==> s +_c {a} <=_c t`,
  ("@binding:Library/card.ml:907:4:CARD_LT_IMP_SUC_LE:0", {miz|!(s:A->bool) (t:B->bool) (a:C). (s <_c t ==> s +_c {a} <=_c t)
proof
  (!(s :A->bool).
   (!(t :B->bool).
    (!(a :C). s <=_c t /\ ~(s =_c t) ==> s +_c {a} <=_c t))) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    let a be C;
    assume s <=_c t /\ ~(s =_c t) [hyp];
    s <=_c t [part] by MESON_TAC, hyp;
    ~(s =_c t) [part2] by MESON_TAC, hyp;
    now [sufficient3]
      let f be A->B;
      assume forall x. x IN s ==> f x IN t [hyp2];
      assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp3];
      thus s +_c {a} <=_c t
      proof
        exists b. b IN t DIFF IMAGE f s [first]
        proof
          exists f'.
              ~((forall x. x IN s ==> f' x IN t) /\
                (forall y. y IN t ==> (existsunique x. x IN s /\ f' x = y)))
              ==> (exists b. b IN t DIFF IMAGE f s) [sufficient5]
          proof
            take f;
          qed by ASM SET_TAC [], hyp2, hyp3;
          ~(exists f.
                (forall x. x IN s ==> f x IN t) /\
                (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)))
          ==> (exists b. b IN t DIFF IMAGE f s) [sufficient4] by REWRITE_TAC [NOT_EXISTS_THM; LEFT_IMP_FORALL_THM], sufficient5;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [eq_c])), part2, hyp2, hyp3, sufficient4;
        (exists b. b IN t DIFF IMAGE f s) ==> s +_c {a} <=_c t [second]
        proof
          forall b. b IN t /\ ~(b IN IMAGE f s) ==> s +_c {a} <=_c t [sufficient6]
          proof
            let b be B;
            b IN t /\ (forall x. x IN s ==> ~(f x = b)) ==> s +_c {a} <=_c t [sufficient7]
            proof
              assume b IN t /\ (forall x. x IN s ==> ~(f x = b)) [hyp4];
              b IN t [part3] by MESON_TAC, hyp4;
              forall x. x IN s ==> ~(f x = b) [part4] by MESON_TAC, hyp4;
              s +_c {a} <=_c IMAGE f s +_c {b} /\ IMAGE f s +_c {b} <=_c t [sufficient8]
              proof
                thus s +_c {a} <=_c IMAGE f s +_c {b}
                proof
                  IMAGE f s =_c s [sufficient17] by MATCH_MP_TAC CARD_EQ_IMAGE, hyp3;
                  s =_c IMAGE f s [sufficient16] by ONCE_REWRITE_TAC [CARD_EQ_SYM], sufficient17;
                  s <=_c IMAGE f s [sufficient15] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient16;
                  s <=_c IMAGE f s /\ {a} <=_c {b} [sufficient14] by SIMP_TAC [CARD_LE_CARD; FINITE_SING; CARD_SING; LE_REFL], part2, hyp2, hyp3, part3, part4, sufficient15;
                qed by MATCH_MP_TAC CARD_LE_ADD, sufficient14;
                thus IMAGE f s +_c {b} <=_c t
                proof
                  IMAGE f s INTER {b} = {} [first2] by ASM SET_TAC [], part2, hyp2, hyp3, part3, part4;
                  IMAGE f s UNION {b} =_c IMAGE f s +_c {b} ==> IMAGE f s +_c {b} <=_c t [second2]
                  proof
                    IMAGE f s UNION {b} SUBSET t [sufficient13] by ASM SET_TAC [], part2, hyp2, hyp3, part3, part4;
                    IMAGE f s UNION {b} <=_c t [sufficient12] by MATCH_MP_TAC CARD_LE_SUBSET, sufficient13;
                    IMAGE f s +_c {b} <=_c IMAGE f s UNION {b} ==> IMAGE f s +_c {b} <=_c t [sufficient11] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient12;
                    IMAGE f s +_c {b} =_c IMAGE f s UNION {b} ==> IMAGE f s +_c {b} <=_c t [sufficient10] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE)), part2, hyp2, hyp3, part3, part4, sufficient11;
                  qed by ONCE_REWRITE_TAC [CARD_EQ_SYM], sufficient10;
                  (IMAGE f s INTER {b} = {}
                   ==> IMAGE f s UNION {b} =_c IMAGE f s +_c {b})
                  ==> IMAGE f s +_c {b} <=_c t [sufficient9] by ANTS_TAC, part2, hyp2, hyp3, part3, part4, first2, second2;
                qed by W
                  ((o)
                     ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) CARD_DISJOINT_UNION)) lhand)
                     snd), part2, hyp2, hyp3, part3, part4, sufficient9;
              end;
            qed by TRANS_TAC CARD_LE_TRANS `IMAGE (f:A->B) s +_c {b:B}`, part2, hyp2, hyp3, part3, part4, sufficient8;
          qed by SIMP_TAC
            [SET_RULE `~(b IN IMAGE f s) <=> !x. x IN s ==> ~(f x = b)`], part2, hyp2, hyp3, sufficient7;
        qed by REWRITE_TAC [IN_DIFF; LEFT_IMP_EXISTS_THM], sufficient6;
      qed by SUBGOAL_THEN `?b. b IN t DIFF IMAGE (f:A->B) s` MP_TAC, part2, hyp2, hyp3, first, second;
    end;
    (exists f.
         (forall x. x IN s ==> f x IN t) /\
         (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
    ==> s +_c {a} <=_c t [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), part2, sufficient3;
  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [le_c])), part, part2, sufficient2;
qed by REWRITE_TAC [CARD_LT_LE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key to arithmetic on infinite cardinals: k^2 = k.                     *)
(* ------------------------------------------------------------------------- *)

let CARD_SQUARE_INFINITE = Miz3_inline.prove
 (`!k:A->bool. INFINITE k ==> (k *_c k =_c k)`,
  ("@binding:Library/card.ml:935:4:CARD_SQUARE_INFINITE:0", {miz|!(k:A->bool).
    (INFINITE:(A->bool)->bool) (k:A->bool)
    ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [1]
proof
  let k be A->bool;
  assume (INFINITE:(A->bool)->bool) (k:A->bool) [2];
  !(P:((A#A)#A->bool)->bool).
      (\(R:(A#A)#A->bool).
           ?(s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (s:A->bool) SUBSET (k:A->bool) /\
               (!(x:A#A) (y:A).
                    (R:(A#A)#A->bool) ((x:A#A),(y:A))
                    ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                        (y:A) IN (s:A->bool)) /\
               (!(x:A#A).
                    (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                    ==> (?!(y:A).
                             (y:A) IN (s:A->bool) /\
                             (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
               (!(y:A).
                    (y:A) IN (s:A->bool)
                    ==> (?!(x:A#A).
                             (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                             (R:(A#A)#A->bool) ((x:A#A),(y:A))))) =
      (P:((A#A)#A->bool)->bool)
      ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [3]
  proof
    let P be ((A#A)#A->bool)->bool;
    assume (\(R:(A#A)#A->bool).
                ?(s:A->bool).
                    (INFINITE:(A->bool)->bool) (s:A->bool) /\
                    (s:A->bool) SUBSET (k:A->bool) /\
                    (!(x:A#A) (y:A).
                         (R:(A#A)#A->bool) ((x:A#A),(y:A))
                         ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                             (y:A) IN (s:A->bool)) /\
                    (!(x:A#A).
                         (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                         ==> (?!(y:A).
                                  (y:A) IN (s:A->bool) /\
                                  (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                    (!(y:A).
                         (y:A) IN (s:A->bool)
                         ==> (?!(x:A#A).
                                  (x:A#A) IN
                                  (s:A->bool) *_c (s:A->bool) /\
                                  (R:(A#A)#A->bool) ((x:A#A),(y:A))))) =
           (P:((A#A)#A->bool)->bool) [4];
    !(s:A->bool).
        (s:A->bool) SUBSET (k:A->bool) /\ (:num) =_c (s:A->bool)
        ==> (INFINITE:(A->bool)->bool) (s:A->bool) /\
            (s:A->bool) SUBSET (k:A->bool) /\
            (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [5]
    proof
      let s be A->bool;
      (:num) =_c (s:A->bool)
      ==> (s:A->bool) SUBSET (k:A->bool)
      ==> (INFINITE:(A->bool)->bool) (s:A->bool) /\
          (s:A->bool) SUBSET (k:A->bool) /\
          (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [6]
      proof
        assume (:num) =_c (s:A->bool) [7];
        assume (s:A->bool) SUBSET (k:A->bool) [8];
        (INFINITE:(A->bool)->bool) (s:A->bool) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [num_INFINITE; CARD_INFINITE_CONG]),8,7;
        (s:A->bool) *_c (s:A->bool) =_c (:num)
        ==> (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (FIRST_ASSUM
  (fun th ->
     DISCH_THEN ((o) ((o) ACCEPT_TAC (MATCH_MP CARD_EQ_TRANS)) (C CONJ th)))),8,7;
        (s:A->bool) *_c (s:A->bool) =_c (:num) *_c (:num) /\
        (:num) *_c (:num) =_c (:num)
        ==> (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_TRANS))),8,7,10;
        (s:A->bool) *_c (s:A->bool) =_c (:num) *_c (:num)
        ==> (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (C CONJ CARD_SQUARE_NUM))),8,7,11;
        (:num) *_c (:num) =_c (s:A->bool) *_c (s:A->bool)
        ==> (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [CARD_EQ_SYM]),8,7,12;
        (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP CARD_MUL_CONG (CONJ th th)))),8,7,13;
        (INFINITE:(A->bool)->bool) (s:A->bool) /\
        (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,7,9,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),8,7,15;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
    !(u:A->bool).
        (u:A->bool) SUBSET (k:A->bool) /\ (:num) =_c (u:A->bool)
        ==> (INFINITE:(A->bool)->bool) (u:A->bool) /\
            (u:A->bool) SUBSET (k:A->bool) /\
            (u:A->bool) *_c (u:A->bool) =_c (u:A->bool) [16]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "s:A->bool")),5;
    (?(u:A->bool).
         (u:A->bool) SUBSET (k:A->bool) /\ (:num) =_c (u:A->bool))
    ==> (?(s:A->bool).
             (INFINITE:(A->bool)->bool) (s:A->bool) /\
             (s:A->bool) SUBSET (k:A->bool) /\
             (s:A->bool) *_c (s:A->bool) =_c (s:A->bool)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),16;
    (:num) <=_c (k:A->bool)
    ==> (?(s:A->bool).
             (INFINITE:(A->bool)->bool) (s:A->bool) /\
             (s:A->bool) SUBSET (k:A->bool) /\
             (s:A->bool) *_c (s:A->bool) =_c (s:A->bool)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARD_LE_EQ_SUBSET]),17;
    ?(s:A->bool).
        (INFINITE:(A->bool)->bool) (s:A->bool) /\
        (s:A->bool) SUBSET (k:A->bool) /\
        (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INFINITE_CARD_LE]))),2,18;
    ?(s:A->bool) (x:(A#A)#A->bool).
        (INFINITE:(A->bool)->bool) (s:A->bool) /\
        (s:A->bool) SUBSET (k:A->bool) /\
        (!(x':A#A) (y:A).
             (x:(A#A)#A->bool) ((x':A#A),(y:A))
             ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                 (y:A) IN (s:A->bool)) /\
        (!(x':A#A).
             (x':A#A) IN (s:A->bool) *_c (s:A->bool)
             ==> (?!(y:A).
                      (y:A) IN (s:A->bool) /\
                      (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
        (!(y:A).
             (y:A) IN (s:A->bool)
             ==> (?!(x':A#A).
                      (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                      (x:(A#A)#A->bool) ((x':A#A),(y:A)))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; GSYM EQ_C]),2,19;
    ?(x:(A#A)#A->bool) (s:A->bool).
        (INFINITE:(A->bool)->bool) (s:A->bool) /\
        (s:A->bool) SUBSET (k:A->bool) /\
        (!(x':A#A) (y:A).
             (x:(A#A)#A->bool) ((x':A#A),(y:A))
             ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                 (y:A) IN (s:A->bool)) /\
        (!(x':A#A).
             (x':A#A) IN (s:A->bool) *_c (s:A->bool)
             ==> (?!(y:A).
                      (y:A) IN (s:A->bool) /\
                      (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
        (!(y:A).
             (y:A) IN (s:A->bool)
             ==> (?!(x':A#A).
                      (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                      (x:(A#A)#A->bool) ((x':A#A),(y:A)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),2,20;
    ?(x:(A#A)#A->bool).
        (\(R:(A#A)#A->bool).
             ?(s:A->bool).
                 (INFINITE:(A->bool)->bool) (s:A->bool) /\
                 (s:A->bool) SUBSET (k:A->bool) /\
                 (!(x':A#A) (y:A).
                      (R:(A#A)#A->bool) ((x':A#A),(y:A))
                      ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                          (y:A) IN (s:A->bool)) /\
                 (!(x':A#A).
                      (x':A#A) IN (s:A->bool) *_c (s:A->bool)
                      ==> (?!(y:A).
                               (y:A) IN (s:A->bool) /\
                               (R:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
                 (!(y:A).
                      (y:A) IN (s:A->bool)
                      ==> (?!(x':A#A).
                               (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                               (R:(A#A)#A->bool) ((x':A#A),(y:A)))))
        (x:(A#A)#A->bool) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),2,21;
    ?(x:(A#A)#A->bool). (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),2,4,22;
    !(x:(A#A)#A->bool).
        ((INFINITE:(A->bool)->bool)
         {(z:A) | ?(p1:A) (p2:A).
                      (x:(A#A)#A->bool) (((p1:A),(p2:A)),(z:A))} /\
         (!(x':A).
              (?(p1:A) (p2:A).
                   (x:(A#A)#A->bool) (((p1:A),(p2:A)),(x':A)))
              ==> (x':A) IN (k:A->bool)) /\
         (!(p1:A) (p2:A) (y:A).
              (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))
              ==> ((?(p1':A) (p2':A).
                        (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p1:A))) /\
                   (?(p1':A) (p2':A).
                        (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p2:A)))) /\
                  (?(p1':A) (p2':A).
                       (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A)))) /\
         (!(p1:A) (p2:A).
              (?(p1':A) (p2':A).
                   (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p1:A))) /\
              (?(p1':A) (p2':A).
                   (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p2:A)))
              ==> (?(y:A).
                       (?(p1':A) (p2':A).
                            (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A))) /\
                       (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                  (!(y:A) (x':A).
                       ((?(p1':A) (p2':A).
                             (x:(A#A)#A->bool)
                             (((p1':A),(p2':A)),(y:A))) /\
                        (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                       (?(p1':A) (p2':A).
                            (x:(A#A)#A->bool)
                            (((p1':A),(p2':A)),(x':A))) /\
                       (x:(A#A)#A->bool) (((p1:A),(p2:A)),(x':A))
                       ==> (y:A) = (x':A))) /\
         (!(y:A).
              (?(p1:A) (p2:A).
                   (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A)))
              ==> (?(p1:A) (p2:A).
                       ((?(p1':A) (p2':A).
                             (x:(A#A)#A->bool)
                             (((p1':A),(p2':A)),(p1:A))) /\
                        (?(p1':A) (p2':A).
                             (x:(A#A)#A->bool)
                             (((p1':A),(p2':A)),(p2:A)))) /\
                       (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                  (!(p1:A) (p2:A) (p1':A) (p2':A).
                       (((?(p1'':A) (p2'':A).
                              (x:(A#A)#A->bool)
                              (((p1'':A),(p2'':A)),(p1:A))) /\
                         (?(p1'':A) (p2'':A).
                              (x:(A#A)#A->bool)
                              (((p1'':A),(p2'':A)),(p2:A)))) /\
                        (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                       ((?(p1'':A) (p2'':A).
                             (x:(A#A)#A->bool)
                             (((p1'':A),(p2'':A)),(p1':A))) /\
                        (?(p1'':A) (p2'':A).
                             (x:(A#A)#A->bool)
                             (((p1'':A),(p2'':A)),(p2':A)))) /\
                       (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A))
                       ==> (p1:A) = (p1':A) /\ (p2:A) = (p2':A)))) =
        ((INFINITE:(A->bool)->bool)
         {(z:A) | ?(x':A) (y:A).
                      (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))} /\
         (!(x':A) (y:A) (z:A).
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
              ==> (x':A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x':A) (y:A).
              (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
              (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
         (!(x':A) (y:A).
              (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                  (?(u:A) (v:A).
                       (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x':A) (y:A) (z1:A) (z2:A).
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [24]
    proof
      let x be (A#A)#A->bool;
      ((!(x':A).
            (?(p1:A) (p2:A).
                 (x:(A#A)#A->bool) (((p1:A),(p2:A)),(x':A)))
            ==> (x':A) IN (k:A->bool)) /\
       (!(p1:A) (p2:A) (y:A).
            (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))
            ==> ((?(p1':A) (p2':A).
                      (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p1:A))) /\
                 (?(p1':A) (p2':A).
                      (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p2:A)))) /\
                (?(p1':A) (p2':A).
                     (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A)))) /\
       (!(p1:A) (p2:A).
            (?(p1':A) (p2':A).
                 (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p1:A))) /\
            (?(p1':A) (p2':A).
                 (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p2:A)))
            ==> (?(y:A).
                     (?(p1':A) (p2':A).
                          (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A))) /\
                     (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                (!(y:A) (x':A).
                     ((?(p1':A) (p2':A).
                           (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A))) /\
                      (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                     (?(p1':A) (p2':A).
                          (x:(A#A)#A->bool) (((p1':A),(p2':A)),(x':A))) /\
                     (x:(A#A)#A->bool) (((p1:A),(p2:A)),(x':A))
                     ==> (y:A) = (x':A))) /\
       (!(y:A).
            (?(p1:A) (p2:A). (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A)))
            ==> (?(p1:A) (p2:A).
                     ((?(p1':A) (p2':A).
                           (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p1:A))) /\
                      (?(p1':A) (p2':A).
                           (x:(A#A)#A->bool) (((p1':A),(p2':A)),(p2:A)))) /\
                     (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                (!(p1:A) (p2:A) (p1':A) (p2':A).
                     (((?(p1'':A) (p2'':A).
                            (x:(A#A)#A->bool)
                            (((p1'':A),(p2'':A)),(p1:A))) /\
                       (?(p1'':A) (p2'':A).
                            (x:(A#A)#A->bool)
                            (((p1'':A),(p2'':A)),(p2:A)))) /\
                      (x:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))) /\
                     ((?(p1'':A) (p2'':A).
                           (x:(A#A)#A->bool)
                           (((p1'':A),(p2'':A)),(p1':A))) /\
                      (?(p1'':A) (p2'':A).
                           (x:(A#A)#A->bool)
                           (((p1'':A),(p2'':A)),(p2':A)))) /\
                     (x:(A#A)#A->bool) (((p1':A),(p2':A)),(y:A))
                     ==> (p1:A) = (p1':A) /\ (p2:A) = (p2':A)))) =
      ((!(x':A) (y:A) (z:A).
            (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
            ==> (x':A) IN (k:A->bool) /\
                (y:A) IN (k:A->bool) /\
                (z:A) IN (k:A->bool)) /\
       (!(x':A) (y:A).
            (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
            (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
            ==> (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
       (!(x':A) (y:A).
            (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
            ==> (?(u:A) (v:A).
                     (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
       (!(x':A) (y:A) (z1:A) (z2:A).
            (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
            (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
            ==> (z1:A) = (z2:A)) /\
       (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
            (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
            (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
            ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [25]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
    qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,25;
    !(x:(A#A)#A->bool).
        ((INFINITE:(A->bool)->bool)
         {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))} /\
         {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))} SUBSET
         (k:A->bool) /\
         (!(x':A#A) (y:A).
              (x:(A#A)#A->bool) ((x':A#A),(y:A))
              ==> (x':A#A) IN
                  {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
                  {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                  (y:A) IN
                  {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))}) /\
         (!(x':A#A).
              (x':A#A) IN
              {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
              {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))}
              ==> (?!(y:A).
                       (y:A) IN
                       {(z:A) | ?(p:A#A).
                                    (x:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                       (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
         (!(y:A).
              (y:A) IN
              {(z:A) | ?(p:A#A). (x:(A#A)#A->bool) ((p:A#A),(z:A))}
              ==> (?!(x':A#A).
                       (x':A#A) IN
                       {(z:A) | ?(p:A#A).
                                    (x:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
                       {(z:A) | ?(p:A#A).
                                    (x:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                       (x:(A#A)#A->bool) ((x':A#A),(y:A))))) =
        ((INFINITE:(A->bool)->bool)
         {(z:A) | ?(x':A) (y:A).
                      (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))} /\
         (!(x':A) (y:A) (z:A).
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
              ==> (x':A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x':A) (y:A).
              (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
              (?(u:A) (v:A). (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
         (!(x':A) (y:A).
              (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                  (?(u:A) (v:A).
                       (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x':A) (y:A) (z1:A) (z2:A).
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
              (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [26] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [IN_CARD_MUL;
  EXISTS_PAIR_THM;
  SUBSET;
  FUN_EQ_THM;
  IN_ELIM_THM;
  FORALL_PAIR_THM;
  EXISTS_UNIQUE_THM;
  UNIONS;
  PAIR_EQ]),2,24;
    (\(R:(A#A)#A->bool).
         (INFINITE:(A->bool)->bool)
         {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} /\
         {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} SUBSET
         (k:A->bool) /\
         (!(x:A#A) (y:A).
              (R:(A#A)#A->bool) ((x:A#A),(y:A))
              ==> (x:A#A) IN
                  {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
                  {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                  (y:A) IN
                  {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))}) /\
         (!(x:A#A).
              (x:A#A) IN
              {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
              {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))}
              ==> (?!(y:A).
                       (y:A) IN
                       {(z:A) | ?(p:A#A).
                                    (R:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                       (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
         (!(y:A).
              (y:A) IN
              {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))}
              ==> (?!(x:A#A).
                       (x:A#A) IN
                       {(z:A) | ?(p:A#A).
                                    (R:(A#A)#A->bool) ((p:A#A),(z:A))} *_c
                       {(z:A) | ?(p:A#A).
                                    (R:(A#A)#A->bool) ((p:A#A),(z:A))} /\
                       (R:(A#A)#A->bool) ((x:A#A),(y:A))))) =
    (\(R:(A#A)#A->bool).
         (INFINITE:(A->bool)->bool)
         {(z:A) | ?(x:A) (y:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} /\
         (!(x:A) (y:A) (z:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))
              ==> (x:A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x:A) (y:A).
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
         (!(x:A) (y:A).
              (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                  (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x:A) (y:A) (z1:A) (z2:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z1:A)) /\
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),2,26;
    (\(R:(A#A)#A->bool).
         ?(s:A->bool).
             (s:A->bool) =
             {(z:A) | ?(p:A#A). (R:(A#A)#A->bool) ((p:A#A),(z:A))} /\
             (INFINITE:(A->bool)->bool) (s:A->bool) /\
             (s:A->bool) SUBSET (k:A->bool) /\
             (!(x:A#A) (y:A).
                  (R:(A#A)#A->bool) ((x:A#A),(y:A))
                  ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                      (y:A) IN (s:A->bool)) /\
             (!(x:A#A).
                  (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                  ==> (?!(y:A).
                           (y:A) IN (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
             (!(y:A).
                  (y:A) IN (s:A->bool)
                  ==> (?!(x:A#A).
                           (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A))))) =
    (\(R:(A#A)#A->bool).
         (INFINITE:(A->bool)->bool)
         {(z:A) | ?(x:A) (y:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} /\
         (!(x:A) (y:A) (z:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))
              ==> (x:A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x:A) (y:A).
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
         (!(x:A) (y:A).
              (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                  (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x:A) (y:A) (z1:A) (z2:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z1:A)) /\
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNWIND_THM2]),2,27;
    (\(R:(A#A)#A->bool).
         ?(s:A->bool).
             (INFINITE:(A->bool)->bool) (s:A->bool) /\
             (s:A->bool) SUBSET (k:A->bool) /\
             (!(x:A#A) (y:A).
                  (R:(A#A)#A->bool) ((x:A#A),(y:A))
                  ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                      (y:A) IN (s:A->bool)) /\
             (!(x:A#A).
                  (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                  ==> (?!(y:A).
                           (y:A) IN (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
             (!(y:A).
                  (y:A) IN (s:A->bool)
                  ==> (?!(x:A#A).
                           (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A))))) =
    (\(R:(A#A)#A->bool).
         (INFINITE:(A->bool)->bool)
         {(z:A) | ?(x:A) (y:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} /\
         (!(x:A) (y:A) (z:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))
              ==> (x:A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x:A) (y:A).
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
         (!(x:A) (y:A).
              (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                  (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x:A) (y:A) (z1:A) (z2:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z1:A)) /\
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"INFINITE(s:A->bool) /\\\\ s SUBSET k /\\\\\\n     (!x y. R(x,y) ==> x IN (s *_c s) /\\\\ y IN s) /\\\\\\n     (!x. x IN (s *_c s) ==> ?!y. y IN s /\\\\ R(x,y)) /\\\\\\n     (!y:A. y IN s ==> ?!x. x IN (s *_c s) /\\\\ R(x,y))\\n     ==> (s = {z | ?p. R(p,z)})\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_ELIM_THM]) (MESON_TAC []))) in\nONCE_REWRITE_TAC\n  [MATCH_MP (TAUT (parse_term \"(a ==> b) ==> (a <=> b /\\\\ a)\")) lemma]"),2,28;
    (P:((A#A)#A->bool)->bool) =
    (\(R:(A#A)#A->bool).
         (INFINITE:(A->bool)->bool)
         {(z:A) | ?(x:A) (y:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} /\
         (!(x:A) (y:A) (z:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))
              ==> (x:A) IN (k:A->bool) /\
                  (y:A) IN (k:A->bool) /\
                  (z:A) IN (k:A->bool)) /\
         (!(x:A) (y:A).
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
              (?(u:A) (v:A). (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
              ==> (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
         (!(x:A) (y:A).
              (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
              ==> (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                  (?(u:A) (v:A).
                       (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
         (!(x:A) (y:A) (z1:A) (z2:A).
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z1:A)) /\
              (R:(A#A)#A->bool) (((x:A),(y:A)),(z2:A))
              ==> (z1:A) = (z2:A)) /\
         (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
              (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
              (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
              ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),2,4,29;
    !(c:((A#A)#A->bool)->bool).
        (?(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
        (!(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (INFINITE:(A->bool)->bool)
                 {(z:A) | ?(x':A) (y:A).
                              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))} /\
                 (!(x':A) (y:A) (z:A).
                      (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                      ==> (x':A) IN (k:A->bool) /\
                          (y:A) IN (k:A->bool) /\
                          (z:A) IN (k:A->bool)) /\
                 (!(x':A) (y:A).
                      (?(u:A) (v:A).
                           (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                      (?(u:A) (v:A).
                           (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                      ==> (?(z:A).
                               (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
                 (!(x':A) (y:A).
                      (?(z:A).
                           (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                      ==> (?(u:A) (v:A).
                               (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                          (?(u:A) (v:A).
                               (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
                 (!(x':A) (y:A) (z1:A) (z2:A).
                      (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                      (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                      ==> (z1:A) = (z2:A)) /\
                 (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                      (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                      (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                      ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
        (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
             (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                 (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
        ==> (INFINITE:(A->bool)->bool)
            {(z:A) | ?(x:A) (y:A).
                         (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                         (c:((A#A)#A->bool)->bool)
                         (((x:A),(y:A)),(z:A))} /\
            (!(x:A) (y:A) (z:A).
                 (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                 (c:((A#A)#A->bool)->bool)
                 (((x:A),(y:A)),(z:A))
                 ==> (x:A) IN (k:A->bool) /\
                     (y:A) IN (k:A->bool) /\
                     (z:A) IN (k:A->bool)) /\
            (!(x:A) (y:A).
                 (?(u:A) (v:A).
                      (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                      (c:((A#A)#A->bool)->bool)
                      (((u:A),(v:A)),(x:A))) /\
                 (?(u:A) (v:A).
                      (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                      (c:((A#A)#A->bool)->bool)
                      (((u:A),(v:A)),(y:A)))
                 ==> (?(z:A).
                          (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                          (c:((A#A)#A->bool)->bool)
                          (((x:A),(y:A)),(z:A)))) /\
            (!(x:A) (y:A).
                 (?(z:A).
                      (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                      (c:((A#A)#A->bool)->bool)
                      (((x:A),(y:A)),(z:A)))
                 ==> (?(u:A) (v:A).
                          (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                          (c:((A#A)#A->bool)->bool)
                          (((u:A),(v:A)),(x:A))) /\
                     (?(u:A) (v:A).
                          (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                          (c:((A#A)#A->bool)->bool)
                          (((u:A),(v:A)),(y:A)))) /\
            (!(x:A) (y:A) (z1:A) (z2:A).
                 (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                 (c:((A#A)#A->bool)->bool)
                 (((x:A),(y:A)),(z1:A)) /\
                 (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                 (c:((A#A)#A->bool)->bool)
                 (((x:A),(y:A)),(z2:A))
                 ==> (z1:A) = (z2:A)) /\
            (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                 (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                 (c:((A#A)#A->bool)->bool)
                 (((x1:A),(y1:A)),(z:A)) /\
                 (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                 (c:((A#A)#A->bool)->bool)
                 (((x2:A),(y2:A)),(z:A))
                 ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [31]
    proof
      let c be ((A#A)#A->bool)->bool;
      (!(x:(A#A)#A->bool).
           (c:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)
           ==> (!(x':A) (y:A) (z:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                    ==> (k:A->bool) (x':A) /\
                        (k:A->bool) (y:A) /\
                        (k:A->bool) (z:A)) /\
               (!(x':A) (y:A).
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                    ==> (?(z:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
               (!(x':A) (y:A).
                    (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                    ==> (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                        (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
               (!(x':A) (y:A) (z1:A) (z2:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                    ==> (z1:A) = (z2:A)) /\
               (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                    (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                    (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                    ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
      (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
           (c:((A#A)#A->bool)->bool) (x:(A#A)#A->bool) /\
           (c:((A#A)#A->bool)->bool) (y:(A#A)#A->bool)
           ==> (!(x':(A#A)#A).
                    (x:(A#A)#A->bool) (x':(A#A)#A)
                    ==> (y:(A#A)#A->bool) (x':(A#A)#A)) \/
               (!(x':(A#A)#A).
                    (y:(A#A)#A->bool) (x':(A#A)#A)
                    ==> (x:(A#A)#A->bool) (x':(A#A)#A)))
      ==> (!(x:A) (y:A) (z:A).
               (?(u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
               ==> (k:A->bool) (x:A) /\
                   (k:A->bool) (y:A) /\
                   (k:A->bool) (z:A)) /\
          (!(x:A) (y:A).
               (?(u:A) (v:A) (u':(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u':(A#A)#A->bool) /\
                    (u':(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
               (?(u:A) (v:A) (u':(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u':(A#A)#A->bool) /\
                    (u':(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
               ==> (?(z:A) (u:(A#A)#A->bool).
                        (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                        (u:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
          (!(x:A) (y:A).
               (?(z:A) (u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
               ==> (?(u:A) (v:A) (u':(A#A)#A->bool).
                        (c:((A#A)#A->bool)->bool) (u':(A#A)#A->bool) /\
                        (u':(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                   (?(u:A) (v:A) (u':(A#A)#A->bool).
                        (c:((A#A)#A->bool)->bool) (u':(A#A)#A->bool) /\
                        (u':(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
          (!(x:A) (y:A) (z1:A) (z2:A).
               (?(u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x:A),(y:A)),(z1:A))) /\
               (?(u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x:A),(y:A)),(z2:A)))
               ==> (z1:A) = (z2:A)) /\
          (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
               (?(u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A))) /\
               (?(u:(A#A)#A->bool).
                    (c:((A#A)#A->bool)->bool) (u:(A#A)#A->bool) /\
                    (u:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A)))
               ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [32]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
      (!(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (!(x':A) (y:A) (z:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                    ==> (x':A) IN (k:A->bool) /\
                        (y:A) IN (k:A->bool) /\
                        (z:A) IN (k:A->bool)) /\
               (!(x':A) (y:A).
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                    ==> (?(z:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
               (!(x':A) (y:A).
                    (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                    ==> (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                        (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
               (!(x':A) (y:A) (z1:A) (z2:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                    ==> (z1:A) = (z2:A)) /\
               (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                    (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                    (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                    ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
      (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
           (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
               (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
      ==> (!(x:A) (y:A) (z:A).
               (?(u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x:A),(y:A)),(z:A) IN (u:(A#A)#A->bool))
               ==> (x:A) IN (k:A->bool) /\
                   (y:A) IN (k:A->bool) /\
                   (z:A) IN (k:A->bool)) /\
          (!(x:A) (y:A).
               (?(u:A) (v:A) (u':(A#A)#A->bool).
                    (u':(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((u:A),(v:A)),(x:A) IN (u':(A#A)#A->bool)) /\
               (?(u:A) (v:A) (u':(A#A)#A->bool).
                    (u':(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((u:A),(v:A)),(y:A) IN (u':(A#A)#A->bool))
               ==> (?(z:A) (u:(A#A)#A->bool).
                        (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                        ((x:A),(y:A)),(z:A) IN (u:(A#A)#A->bool))) /\
          (!(x:A) (y:A).
               (?(z:A) (u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x:A),(y:A)),(z:A) IN (u:(A#A)#A->bool))
               ==> (?(u:A) (v:A) (u':(A#A)#A->bool).
                        (u':(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                        ((u:A),(v:A)),(x:A) IN (u':(A#A)#A->bool)) /\
                   (?(u:A) (v:A) (u':(A#A)#A->bool).
                        (u':(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                        ((u:A),(v:A)),(y:A) IN (u':(A#A)#A->bool))) /\
          (!(x:A) (y:A) (z1:A) (z2:A).
               (?(u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x:A),(y:A)),(z1:A) IN (u:(A#A)#A->bool)) /\
               (?(u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x:A),(y:A)),(z2:A) IN (u:(A#A)#A->bool))
               ==> (z1:A) = (z2:A)) /\
          (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
               (?(u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x1:A),(y1:A)),(z:A) IN (u:(A#A)#A->bool)) /\
               (?(u:(A#A)#A->bool).
                    (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                    ((x2:A),(y2:A)),(z:A) IN (u:(A#A)#A->bool))
               ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN]),2,32;
      (!(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (!(x':A) (y:A) (z:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                    ==> (x':A) IN (k:A->bool) /\
                        (y:A) IN (k:A->bool) /\
                        (z:A) IN (k:A->bool)) /\
               (!(x':A) (y:A).
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                    (?(u:A) (v:A).
                         (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                    ==> (?(z:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
               (!(x':A) (y:A).
                    (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                    ==> (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                        (?(u:A) (v:A).
                             (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
               (!(x':A) (y:A) (z1:A) (z2:A).
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                    (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                    ==> (z1:A) = (z2:A)) /\
               (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                    (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                    (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                    ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
      (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
           (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
               (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
      ==> (!(x:A) (y:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z:A))
               ==> (x:A) IN (k:A->bool) /\
                   (y:A) IN (k:A->bool) /\
                   (z:A) IN (k:A->bool)) /\
          (!(x:A) (y:A).
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(x:A))) /\
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(y:A)))
               ==> (?(z:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((x:A),(y:A)),(z:A)))) /\
          (!(x:A) (y:A).
               (?(z:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((x:A),(y:A)),(z:A)))
               ==> (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(x:A))) /\
                   (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(y:A)))) /\
          (!(x:A) (y:A) (z1:A) (z2:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z1:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z2:A))
               ==> (z1:A) = (z2:A)) /\
          (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x1:A),(y1:A)),(z:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x2:A),(y2:A)),(z:A))
               ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS; IN_ELIM_THM]),2,33;
      !(s:(A#A)#A->bool).
          (s:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
          ==> (!(x:(A#A)#A->bool).
                   (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
                   ==> (INFINITE:(A->bool)->bool)
                       {(z:A) | ?(x':A) (y:A).
                                    (x:(A#A)#A->bool)
                                    (((x':A),(y:A)),(z:A))})
          ==> (INFINITE:(A->bool)->bool)
              {(z:A) | ?(x:A) (y:A).
                           (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                           (c:((A#A)#A->bool)->bool)
                           (((x:A),(y:A)),(z:A))} [35]
      proof
        let s be (A#A)#A->bool;
        assume (s:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) [36];
        !(x:A).
            (?(x':A) (y:A). (s:(A#A)#A->bool) (((x':A),(y:A)),(x:A)))
            ==> (?(x':A) (y:A) (u:(A#A)#A->bool).
                     (u:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
                     ((x':A),(y:A)),(x:A) IN (u:(A#A)#A->bool)) [37]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN]),2,36;
        {(z:A) | ?(x:A) (y:A). (s:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} SUBSET
        {(z:A) | ?(x:A) (y:A).
                     (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                     (c:((A#A)#A->bool)->bool)
                     (((x:A),(y:A)),(z:A))} [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; UNIONS]),2,36,37;
        (FINITE:(A->bool)->bool)
        {(z:A) | ?(x:A) (y:A).
                     (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                     (c:((A#A)#A->bool)->bool)
                     (((x:A),(y:A)),(z:A))}
        ==> (FINITE:(A->bool)->bool)
            {(z:A) | ?(x:A) (y:A).
                         (s:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} [39] by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (ONCE_REWRITE_RULE [TAUT (parse_term "a /\\ b ==> c <=> b ==> a ==> c")]
     FINITE_SUBSET)),2,36,38;
        ((s:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
         ==> (INFINITE:(A->bool)->bool)
             {(z:A) | ?(x:A) (y:A).
                          (s:(A#A)#A->bool) (((x:A),(y:A)),(z:A))})
        ==> (INFINITE:(A->bool)->bool)
            {(z:A) | ?(x:A) (y:A).
                         (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                         (c:((A#A)#A->bool)->bool)
                         (((x:A),(y:A)),(z:A))} [40]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INFINITE; CONTRAPOS_THM]),2,36,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:(A#A)#A->bool")))),2,36,40;
      (?(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
      (!(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (INFINITE:(A->bool)->bool)
               {(z:A) | ?(x':A) (y:A).
                            (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))})
      ==> (INFINITE:(A->bool)->bool)
          {(z:A) | ?(x:A) (y:A).
                       (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                       (c:((A#A)#A->bool)->bool)
                       (((x:A),(y:A)),(z:A))} [41]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "s:(A#A)#A->bool")) MP_TAC)),2,35;
      ((!(x:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (!(x':A) (y:A) (z:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                     ==> (x':A) IN (k:A->bool) /\
                         (y:A) IN (k:A->bool) /\
                         (z:A) IN (k:A->bool)) /\
                (!(x':A) (y:A).
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                     ==> (?(z:A).
                              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
                (!(x':A) (y:A).
                     (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                     ==> (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                         (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
                (!(x':A) (y:A) (z1:A) (z2:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                     ==> (z1:A) = (z2:A)) /\
                (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                     (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                     (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                     ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
       (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
            (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
       ==> (!(x:A) (y:A) (z:A).
                (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                (c:((A#A)#A->bool)->bool)
                (((x:A),(y:A)),(z:A))
                ==> (x:A) IN (k:A->bool) /\
                    (y:A) IN (k:A->bool) /\
                    (z:A) IN (k:A->bool)) /\
           (!(x:A) (y:A).
                (?(u:A) (v:A).
                     (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                     (c:((A#A)#A->bool)->bool)
                     (((u:A),(v:A)),(x:A))) /\
                (?(u:A) (v:A).
                     (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                     (c:((A#A)#A->bool)->bool)
                     (((u:A),(v:A)),(y:A)))
                ==> (?(z:A).
                         (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                         (c:((A#A)#A->bool)->bool)
                         (((x:A),(y:A)),(z:A)))) /\
           (!(x:A) (y:A).
                (?(z:A).
                     (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                     (c:((A#A)#A->bool)->bool)
                     (((x:A),(y:A)),(z:A)))
                ==> (?(u:A) (v:A).
                         (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                         (c:((A#A)#A->bool)->bool)
                         (((u:A),(v:A)),(x:A))) /\
                    (?(u:A) (v:A).
                         (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                         (c:((A#A)#A->bool)->bool)
                         (((u:A),(v:A)),(y:A)))) /\
           (!(x:A) (y:A) (z1:A) (z2:A).
                (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                (c:((A#A)#A->bool)->bool)
                (((x:A),(y:A)),(z1:A)) /\
                (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                (c:((A#A)#A->bool)->bool)
                (((x:A),(y:A)),(z2:A))
                ==> (z1:A) = (z2:A)) /\
           (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                (c:((A#A)#A->bool)->bool)
                (((x1:A),(y1:A)),(z:A)) /\
                (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                (c:((A#A)#A->bool)->bool)
                (((x2:A),(y2:A)),(z:A))
                ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A))) /\
      ((?(x:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
       (!(x:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (INFINITE:(A->bool)->bool)
                {(z:A) | ?(x':A) (y:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))})
       ==> (INFINITE:(A->bool)->bool)
           {(z:A) | ?(x:A) (y:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((x:A),(y:A)),(z:A))}) [42]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,34,41;
      (?(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
      ((!(x:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (INFINITE:(A->bool)->bool)
                {(z:A) | ?(x':A) (y:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))}) /\
       (!(x:(A#A)#A->bool).
            (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (!(x':A) (y:A) (z:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                     ==> (x':A) IN (k:A->bool) /\
                         (y:A) IN (k:A->bool) /\
                         (z:A) IN (k:A->bool)) /\
                (!(x':A) (y:A).
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                     ==> (?(z:A).
                              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
                (!(x':A) (y:A).
                     (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                     ==> (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                         (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
                (!(x':A) (y:A) (z1:A) (z2:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                     ==> (z1:A) = (z2:A)) /\
                (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                     (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                     (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                     ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)))) /\
      (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
           (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
               (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
      ==> (INFINITE:(A->bool)->bool)
          {(z:A) | ?(x:A) (y:A).
                       (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                       (c:((A#A)#A->bool)->bool)
                       (((x:A),(y:A)),(z:A))} /\
          (!(x:A) (y:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z:A))
               ==> (x:A) IN (k:A->bool) /\
                   (y:A) IN (k:A->bool) /\
                   (z:A) IN (k:A->bool)) /\
          (!(x:A) (y:A).
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(x:A))) /\
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(y:A)))
               ==> (?(z:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((x:A),(y:A)),(z:A)))) /\
          (!(x:A) (y:A).
               (?(z:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((x:A),(y:A)),(z:A)))
               ==> (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(x:A))) /\
                   (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(y:A)))) /\
          (!(x:A) (y:A) (z1:A) (z2:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z1:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z2:A))
               ==> (z1:A) = (z2:A)) /\
          (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x1:A),(y1:A)),(z:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x2:A),(y2:A)),(z:A))
               ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [43]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(c /\\ d ==> f) /\\ (a /\\ b ==> e)\n      ==> (a /\\ (b /\\ c) /\\ d ==> e /\\ f)"))),2,42;
      (?(x:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
      (!(x:(A#A)#A->bool).
           ((x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (INFINITE:(A->bool)->bool)
                {(z:A) | ?(x':A) (y:A).
                             (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))}) /\
           ((x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
            ==> (!(x':A) (y:A) (z:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                     ==> (x':A) IN (k:A->bool) /\
                         (y:A) IN (k:A->bool) /\
                         (z:A) IN (k:A->bool)) /\
                (!(x':A) (y:A).
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                     (?(u:A) (v:A).
                          (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                     ==> (?(z:A).
                              (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))) /\
                (!(x':A) (y:A).
                     (?(z:A). (x:(A#A)#A->bool) (((x':A),(y:A)),(z:A)))
                     ==> (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(x':A))) /\
                         (?(u:A) (v:A).
                              (x:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
                (!(x':A) (y:A) (z1:A) (z2:A).
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                     (x:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                     ==> (z1:A) = (z2:A)) /\
                (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                     (x:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                     (x:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                     ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)))) /\
      (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
           (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
           (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
           ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
               (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
      ==> (INFINITE:(A->bool)->bool)
          {(z:A) | ?(x:A) (y:A).
                       (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                       (c:((A#A)#A->bool)->bool)
                       (((x:A),(y:A)),(z:A))} /\
          (!(x:A) (y:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z:A))
               ==> (x:A) IN (k:A->bool) /\
                   (y:A) IN (k:A->bool) /\
                   (z:A) IN (k:A->bool)) /\
          (!(x:A) (y:A).
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(x:A))) /\
               (?(u:A) (v:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((u:A),(v:A)),(y:A)))
               ==> (?(z:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((x:A),(y:A)),(z:A)))) /\
          (!(x:A) (y:A).
               (?(z:A).
                    (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                    (c:((A#A)#A->bool)->bool)
                    (((x:A),(y:A)),(z:A)))
               ==> (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(x:A))) /\
                   (?(u:A) (v:A).
                        (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
                        (c:((A#A)#A->bool)->bool)
                        (((u:A),(v:A)),(y:A)))) /\
          (!(x:A) (y:A) (z1:A) (z2:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z1:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x:A),(y:A)),(z2:A))
               ==> (z1:A) = (z2:A)) /\
          (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x1:A),(y1:A)),(z:A)) /\
               (UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
               (c:((A#A)#A->bool)->bool)
               (((x2:A),(y2:A)),(z:A))
               ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)) [44]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [FORALL_AND_THM]),2,43;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
  [TAUT (parse_term "a ==> b /\\ c <=> (a ==> b) /\\ (a ==> c)")]),2,44;
    !(c:((A#A)#A->bool)->bool).
        (?(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
        (!(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (\(R:(A#A)#A->bool).
                      (INFINITE:(A->bool)->bool)
                      {(z:A) | ?(x':A) (y:A).
                                   (R:(A#A)#A->bool)
                                   (((x':A),(y:A)),(z:A))} /\
                      (!(x':A) (y:A) (z:A).
                           (R:(A#A)#A->bool) (((x':A),(y:A)),(z:A))
                           ==> (x':A) IN (k:A->bool) /\
                               (y:A) IN (k:A->bool) /\
                               (z:A) IN (k:A->bool)) /\
                      (!(x':A) (y:A).
                           (?(u:A) (v:A).
                                (R:(A#A)#A->bool)
                                (((u:A),(v:A)),(x':A))) /\
                           (?(u:A) (v:A).
                                (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                           ==> (?(z:A).
                                    (R:(A#A)#A->bool)
                                    (((x':A),(y:A)),(z:A)))) /\
                      (!(x':A) (y:A).
                           (?(z:A).
                                (R:(A#A)#A->bool)
                                (((x':A),(y:A)),(z:A)))
                           ==> (?(u:A) (v:A).
                                    (R:(A#A)#A->bool)
                                    (((u:A),(v:A)),(x':A))) /\
                               (?(u:A) (v:A).
                                    (R:(A#A)#A->bool)
                                    (((u:A),(v:A)),(y:A)))) /\
                      (!(x':A) (y:A) (z1:A) (z2:A).
                           (R:(A#A)#A->bool) (((x':A),(y:A)),(z1:A)) /\
                           (R:(A#A)#A->bool) (((x':A),(y:A)),(z2:A))
                           ==> (z1:A) = (z2:A)) /\
                      (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                           (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                           (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                           ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)))
                 (x:(A#A)#A->bool)) /\
        (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
             (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                 (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
        ==> (\(R:(A#A)#A->bool).
                 (INFINITE:(A->bool)->bool)
                 {(z:A) | ?(x:A) (y:A).
                              (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))} /\
                 (!(x:A) (y:A) (z:A).
                      (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A))
                      ==> (x:A) IN (k:A->bool) /\
                          (y:A) IN (k:A->bool) /\
                          (z:A) IN (k:A->bool)) /\
                 (!(x:A) (y:A).
                      (?(u:A) (v:A).
                           (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                      (?(u:A) (v:A).
                           (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))
                      ==> (?(z:A).
                               (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))) /\
                 (!(x:A) (y:A).
                      (?(z:A). (R:(A#A)#A->bool) (((x:A),(y:A)),(z:A)))
                      ==> (?(u:A) (v:A).
                               (R:(A#A)#A->bool) (((u:A),(v:A)),(x:A))) /\
                          (?(u:A) (v:A).
                               (R:(A#A)#A->bool) (((u:A),(v:A)),(y:A)))) /\
                 (!(x:A) (y:A) (z1:A) (z2:A).
                      (R:(A#A)#A->bool) (((x:A),(y:A)),(z1:A)) /\
                      (R:(A#A)#A->bool) (((x:A),(y:A)),(z2:A))
                      ==> (z1:A) = (z2:A)) /\
                 (!(x1:A) (y1:A) (x2:A) (y2:A) (z:A).
                      (R:(A#A)#A->bool) (((x1:A),(y1:A)),(z:A)) /\
                      (R:(A#A)#A->bool) (((x2:A),(y2:A)),(z:A))
                      ==> (x1:A) = (x2:A) /\ (y1:A) = (y2:A)))
            ((UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
            (c:((A#A)#A->bool)->bool)) [45]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),2,31;
    !(c:((A#A)#A->bool)->bool).
        (?(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
        (!(x:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)) /\
        (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
             (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
             (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
             ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                 (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
        ==> (P:((A#A)#A->bool)->bool)
            ((UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
            (c:((A#A)#A->bool)->bool)) [46] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "P = \\R. INFINITE {z | ?x y. R((x,y),z)} /\\\n              (!x:A y z. R((x,y),z) ==> x IN k /\\ y IN k /\\ z IN k) /\\\n              (!x y. (?u v. R((u,v),x)) /\\ (?u v. R((u,v),y))\n                     ==> ?z. R((x,y),z)) /\\\n              (!x y. (?z. R((x,y),z))\n                     ==> (?u v. R((u,v),x)) /\\ (?u v. R((u,v),y))) /\\\n              (!x y z1 z2. R((x,y),z1) /\\ R((x,y),z2) ==> (z1 = z2)) /\\\n              (!x1 y1 x2 y2 z. R((x1,y1),z) /\\ R((x2,y2),z)\n                               ==> (x1 = x2) /\\ (y1 = y2))")
  SUBST1_TAC),2,4,30,45;
    (?(x:(A#A)#A->bool). (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)) /\
    (!(c:((A#A)#A->bool)->bool).
         (?(x:(A#A)#A->bool).
              (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
         (!(x:(A#A)#A->bool).
              (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
              ==> (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)) /\
         (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
              (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
              (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
              ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                  (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
         ==> (P:((A#A)#A->bool)->bool)
             ((UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
             (c:((A#A)#A->bool)->bool))) [47]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,4,23,46;
    !(s:A->bool) (R:(A#A)#A->bool).
        (!(x:(A#A)#A->bool).
             (?(s':A->bool).
                  (INFINITE:(A->bool)->bool) (s':A->bool) /\
                  (s':A->bool) SUBSET (k:A->bool) /\
                  (!(x':A#A) (y:A).
                       (x:(A#A)#A->bool) ((x':A#A),(y:A))
                       ==> (x':A#A) IN (s':A->bool) *_c (s':A->bool) /\
                           (y:A) IN (s':A->bool)) /\
                  (!(x':A#A).
                       (x':A#A) IN (s':A->bool) *_c (s':A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s':A->bool) /\
                                (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
                  (!(y:A).
                       (y:A) IN (s':A->bool)
                       ==> (?!(x':A#A).
                                (x':A#A) IN
                                (s':A->bool) *_c (s':A->bool) /\
                                (x:(A#A)#A->bool) ((x':A#A),(y:A))))) /\
             (R:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
             ==> (R:(A#A)#A->bool) = (x:(A#A)#A->bool))
        ==> (INFINITE:(A->bool)->bool) (s:A->bool) /\
            (s:A->bool) SUBSET (k:A->bool) /\
            (!(x:A#A) (y:A).
                 (R:(A#A)#A->bool) ((x:A#A),(y:A))
                 ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                     (y:A) IN (s:A->bool)) /\
            (!(x:A#A).
                 (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
            (!(y:A).
                 (y:A) IN (s:A->bool)
                 ==> (?!(x:A#A).
                          (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                          (R:(A#A)#A->bool) ((x:A#A),(y:A))))
        ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [48]
    proof
      let s be A->bool;
      let R be (A#A)#A->bool;
      assume !(x:(A#A)#A->bool).
                 (?(s:A->bool).
                      (INFINITE:(A->bool)->bool) (s:A->bool) /\
                      (s:A->bool) SUBSET (k:A->bool) /\
                      (!(x':A#A) (y:A).
                           (x:(A#A)#A->bool) ((x':A#A),(y:A))
                           ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                               (y:A) IN (s:A->bool)) /\
                      (!(x':A#A).
                           (x':A#A) IN (s:A->bool) *_c (s:A->bool)
                           ==> (?!(y:A).
                                    (y:A) IN (s:A->bool) /\
                                    (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool)
                           ==> (?!(x':A#A).
                                    (x':A#A) IN
                                    (s:A->bool) *_c (s:A->bool) /\
                                    (x:(A#A)#A->bool) ((x':A#A),(y:A))))) /\
                 (R:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
                 ==> (R:(A#A)#A->bool) = (x:(A#A)#A->bool) [49];
      assume (INFINITE:(A->bool)->bool) (s:A->bool) /\
             (s:A->bool) SUBSET (k:A->bool) /\
             (!(x:A#A) (y:A).
                  (R:(A#A)#A->bool) ((x:A#A),(y:A))
                  ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                      (y:A) IN (s:A->bool)) /\
             (!(x:A#A).
                  (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                  ==> (?!(y:A).
                           (y:A) IN (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
             (!(y:A).
                  (y:A) IN (s:A->bool)
                  ==> (?!(x:A#A).
                           (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)))) [50];
      (!(x:A#A) (y:A).
           (R:(A#A)#A->bool) ((x:A#A),(y:A))
           ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
               (y:A) IN (s:A->bool)) /\
      (!(x:A#A).
           (x:A#A) IN (s:A->bool) *_c (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\
                    (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
      (!(y:A).
           (y:A) IN (s:A->bool)
           ==> (?!(x:A#A).
                    (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                    (R:(A#A)#A->bool) ((x:A#A),(y:A)))) [51]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),2,50,49;
      ?(R:(A#A)#A->bool).
          (!(x:A#A) (y:A).
               (R:(A#A)#A->bool) ((x:A#A),(y:A))
               ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                   (y:A) IN (s:A->bool)) /\
          (!(x:A#A).
               (x:A#A) IN (s:A->bool) *_c (s:A->bool)
               ==> (?!(y:A).
                        (y:A) IN (s:A->bool) /\
                        (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
          (!(y:A).
               (y:A) IN (s:A->bool)
               ==> (?!(x:A#A).
                        (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                        (R:(A#A)#A->bool) ((x:A#A),(y:A)))) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "R:(A#A)#A->bool")),2,50,49,51;
      (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQ_C]),2,50,49,52;
      (s:A->bool) *_c (s:A->bool) =_c (s:A->bool)
      ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [54]
      proof
        assume (s:A->bool) *_c (s:A->bool) =_c (s:A->bool) [55];
        (s:A->bool) +_c (s:A->bool) <=_c (s:A->bool) *_c (s:A->bool) /\
        (s:A->bool) *_c (s:A->bool) <=_c (s:A->bool) [56]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [CARD_EQ_IMP_LE; CARD_ADD_LE_MUL_INFINITE]),2,50,49,55;
        (s:A->bool) +_c (s:A->bool) <=_c (s:A->bool) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(s:A->bool) *_c s")),2,50,49,55,56;
        (s:A->bool) +_c (s:A->bool) <=_c (s:A->bool)
        ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [58]
        proof
          assume (s:A->bool) +_c (s:A->bool) <=_c (s:A->bool) [59];
          !(x:A).
              ~((x:A) IN (s:A->bool) /\
                (x:A) IN (k:A->bool) /\
                ~((x:A) IN (s:A->bool))) [60]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),2,50,49,55,59;
          (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) = {} [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_DIFF; NOT_IN_EMPTY]),2,50,49,55,59,60;
          (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) = {}
          ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [62]
          proof
            assume (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) = {} [63];
            (k:A->bool) DIFF (s:A->bool) <=_c (s:A->bool)
            ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [64]
            proof
              assume (k:A->bool) DIFF (s:A->bool) <=_c (s:A->bool) [65];
              (!(x:A). (x:A) IN (s:A->bool) ==> (x:A) IN (k:A->bool))
              ==> (!(x:A).
                       ((x:A) IN (k:A->bool)) =
                       ((x:A) IN (s:A->bool) \/
                        (x:A) IN (k:A->bool) /\ ~((x:A) IN (s:A->bool)))) [66]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,50,49,55,59,63,65;
              (s:A->bool) SUBSET (k:A->bool)
              ==> (k:A->bool) =
                  (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_UNION; IN_DIFF]),2,50,49,55,59,63,65,66;
              (k:A->bool) =
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT1) CONJUNCT2)),2,50,49,55,59,63,65,67;
              (s:A->bool) SUBSET
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) /\
              (s:A->bool) =_c (s:A->bool) [69]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [CARD_EQ_REFL; SUBSET; IN_UNION]),2,50,49,55,59,63,65;
              ?(u:A->bool).
                  (u:A->bool) SUBSET
                  (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) /\
                  (s:A->bool) =_c (u:A->bool) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:A->bool")),2,50,49,55,59,63,65,69;
              (s:A->bool) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_LE_EQ_SUBSET]),2,50,49,55,59,63,65,70;
              (s:A->bool) *_c (s:A->bool) <=_c (s:A->bool) /\
              (s:A->bool) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_EQ_IMP_LE]),2,50,49,55,59,63,65,71;
              (s:A->bool) *_c (s:A->bool) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "s:A->bool")),2,50,49,55,59,63,65,72;
              ((s:A->bool) +_c (s:A->bool)) *_c
              ((s:A->bool) +_c (s:A->bool)) <=_c
              (s:A->bool) *_c (s:A->bool) /\
              (s:A->bool) *_c (s:A->bool) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_MUL]),2,50,49,55,59,63,65,73;
              ((s:A->bool) +_c (s:A->bool)) *_c
              ((s:A->bool) +_c (s:A->bool)) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(s:A->bool) *_c s")),2,50,49,55,59,63,65,74;
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) <=_c
              ((s:A->bool) +_c (s:A->bool)) *_c
              ((s:A->bool) +_c (s:A->bool)) /\
              ((s:A->bool) +_c (s:A->bool)) *_c
              ((s:A->bool) +_c (s:A->bool)) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_ADD; CARD_LE_MUL; CARD_LE_REFL]),2,50,49,55,59,63,65,75;
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "((s:A->bool) +_c s) *_c (s +_c s)")),2,50,49,55,59,63,65,76;
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) <=_c
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) /\
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) +_c (k:A->bool) DIFF (s:A->bool)) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DISJOINT_UNION; CARD_EQ_IMP_LE; CARD_MUL_CONG]),2,50,49,55,59,63,65,77;
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) <=_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "((s:A->bool) +_c (k DIFF s:A->bool)) *_c (s +_c k DIFF s)")),2,50,49,55,59,63,65,78;
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) *_c
              ((s:A->bool) UNION (k:A->bool) DIFF (s:A->bool)) =_c
              (s:A->bool) UNION (k:A->bool) DIFF (s:A->bool) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_SQUARE]),2,50,49,55,59,63,65,79;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "k = (s:A->bool) UNION (k DIFF s)") SUBST1_TAC),2,50,49,55,59,63,65,68,80;
            (s:A->bool) <=_c (k:A->bool) DIFF (s:A->bool)
            ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [81]
            proof
              assume (s:A->bool) <=_c (k:A->bool) DIFF (s:A->bool) [82];
              !(d:A->bool).
                  (s:A->bool) =_c (d:A->bool)
                  ==> (d:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool)
                  ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [83]
              proof
                let d be A->bool;
                assume (s:A->bool) =_c (d:A->bool) [84];
                assume (d:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool) [85];
                (!(x:A).
                     (x:A) IN (d:A->bool)
                     ==> (x:A) IN (k:A->bool) /\
                         ~((x:A) IN (s:A->bool)))
                ==> (!(x:A).
                         ~((x:A) IN (s:A->bool) /\
                           (x:A) IN (k:A->bool) /\
                           ~((x:A) IN (s:A->bool))))
                ==> (!(p1:A) (p2:A).
                         ~(((p1:A) IN (s:A->bool) /\
                            (p2:A) IN (d:A->bool)) /\
                           ((p1:A) IN (d:A->bool) /\
                            (p2:A) IN (s:A->bool) \/
                            (p1:A) IN (d:A->bool) /\
                            (p2:A) IN (d:A->bool)))) [86]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),2,50,49,55,59,84;
                (d:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool)
                ==> (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) =
                    {}
                ==> ((s:A->bool) *_c (d:A->bool)) INTER
                    ((d:A->bool) *_c (s:A->bool) UNION
                     (d:A->bool) *_c (d:A->bool)) =
                    {} [87] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  SUBSET;
  FORALL_PAIR_THM;
  NOT_IN_EMPTY;
  IN_INTER;
  IN_UNION;
  IN_CARD_MUL;
  IN_DIFF]),2,50,49,55,59,84,86;
                (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) = {}
                ==> ((s:A->bool) *_c (d:A->bool)) INTER
                    ((d:A->bool) *_c (s:A->bool) UNION
                     (d:A->bool) *_c (d:A->bool)) =
                    {} [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d SUBSET (k DIFF s:A->bool)")),2,50,49,55,59,85,84,87;
                ((s:A->bool) *_c (d:A->bool)) INTER
                ((d:A->bool) *_c (s:A->bool) UNION
                 (d:A->bool) *_c (d:A->bool)) =
                {} [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "s INTER (k DIFF s:A->bool) = {}")),2,50,49,55,59,63,85,84,88;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                ((d:A->bool) *_c (s:A->bool) UNION
                 (d:A->bool) *_c (d:A->bool)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_DISJOINT_UNION),2,50,49,55,59,63,85,84,89;
                (!(x:A).
                     (x:A) IN (d:A->bool)
                     ==> (x:A) IN (k:A->bool) /\
                         ~((x:A) IN (s:A->bool)))
                ==> (!(x:A).
                         ~((x:A) IN (s:A->bool) /\
                           (x:A) IN (k:A->bool) /\
                           ~((x:A) IN (s:A->bool))))
                ==> (!(p1:A) (p2:A).
                         ~(((p1:A) IN (d:A->bool) /\
                            (p2:A) IN (s:A->bool)) /\
                           (p1:A) IN (d:A->bool) /\
                           (p2:A) IN (d:A->bool))) [91]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),2,50,49,55,59,84;
                (d:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool)
                ==> (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) =
                    {}
                ==> ((d:A->bool) *_c (s:A->bool)) INTER
                    ((d:A->bool) *_c (d:A->bool)) =
                    {} [92] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  SUBSET;
  FORALL_PAIR_THM;
  NOT_IN_EMPTY;
  IN_INTER;
  IN_UNION;
  IN_CARD_MUL;
  IN_DIFF]),2,50,49,55,59,84,91;
                (s:A->bool) INTER ((k:A->bool) DIFF (s:A->bool)) = {}
                ==> ((d:A->bool) *_c (s:A->bool)) INTER
                    ((d:A->bool) *_c (d:A->bool)) =
                    {} [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d SUBSET (k DIFF s:A->bool)")),2,50,49,55,59,85,84,92;
                ((d:A->bool) *_c (s:A->bool)) INTER
                ((d:A->bool) *_c (d:A->bool)) =
                {} [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "s INTER (k DIFF s:A->bool) = {}")),2,50,49,55,59,63,85,84,93;
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_DISJOINT_UNION),2,50,49,55,59,63,85,84,94;
                (s:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (d:A->bool) /\
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_EQ_REFL]),2,50,49,55,59,63,85,84,95;
                (s:A->bool) *_c (d:A->bool) +_c
                ((d:A->bool) *_c (s:A->bool) UNION
                 (d:A->bool) *_c (d:A->bool)) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) [97]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD_CONG),2,50,49,55,59,63,85,84,96;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                ((d:A->bool) *_c (s:A->bool) UNION
                 (d:A->bool) *_c (d:A->bool)) /\
                (s:A->bool) *_c (d:A->bool) +_c
                ((d:A->bool) *_c (s:A->bool) UNION
                 (d:A->bool) *_c (d:A->bool)) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,50,49,55,59,63,85,84,90,97;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS
  (parse_term "((s:A->bool) *_c d) +_c ((d *_c s) UNION (d *_c d))")),2,50,49,55,59,63,85,84,98;
                (d:A->bool) =_c (s:A->bool) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),2,50,49,55,59,63,85,84,84;
                (s:A->bool) =_c (s:A->bool) /\
                (d:A->bool) =_c (s:A->bool) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CARD_EQ_REFL]),2,50,49,55,59,63,85,84,100;
                (s:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (s:A->bool) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_MUL_CONG),2,50,49,55,59,63,85,84,101;
                (d:A->bool) =_c (s:A->bool) /\
                (s:A->bool) =_c (s:A->bool) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CARD_EQ_REFL]),2,50,49,55,59,63,85,84,100;
                (d:A->bool) *_c (s:A->bool) =_c
                (s:A->bool) *_c (s:A->bool) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_MUL_CONG),2,50,49,55,59,63,85,84,103;
                (d:A->bool) =_c (s:A->bool) /\
                (d:A->bool) =_c (s:A->bool) [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CARD_EQ_REFL]),2,50,49,55,59,63,85,84,100;
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (s:A->bool) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_MUL_CONG),2,50,49,55,59,63,85,84,105;
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ (MATCH_MP_TAC CARD_ADD_CONG) CONJ_TAC)),2,50,49,55,59,63,85,84,102,104,106;
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) =_c
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) [108]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REPEAT (then_ (MATCH_MP_TAC CARD_ADD_CONG) (ASM_REWRITE_TAC []))),2,50,49,55,59,63,85,84;
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) <=_c
                (s:A->bool) +_c (s:A->bool) /\
                (s:A->bool) +_c (s:A->bool) <=_c (s:A->bool) [109]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_LE_ADD; CARD_LE_REFL]),2,50,49,55,59,63,85,84;
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) <=_c
                (s:A->bool) [110]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(s:A->bool) +_c s")),2,50,49,55,59,63,85,84,109;
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) =_c
                (s:A->bool) [111]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_ADDR]),2,50,49,55,59,63,85,84,110;
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) =_c
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) /\
                (s:A->bool) +_c (s:A->bool) +_c (s:A->bool) =_c
                (s:A->bool) [112]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,50,49,55,59,63,85,84,108,111;
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) =_c
                (s:A->bool) [113]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(s:A->bool) +_c s +_c s")),2,50,49,55,59,63,85,84,112;
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) /\
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) +_c
                (s:A->bool) *_c (s:A->bool) =_c
                (s:A->bool) [114]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,50,49,55,59,63,85,84,107,113;
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) [115]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS
  (parse_term "(s:A->bool *_c s) +_c (s *_c s) +_c (s *_c s)")),2,50,49,55,59,63,85,84,114;
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) /\
                (s:A->bool) =_c (d:A->bool) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,50,49,55,59,63,85,84,115;
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "s:A->bool")),2,50,49,55,59,63,85,84,116;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) /\
                (s:A->bool) *_c (d:A->bool) +_c
                (d:A->bool) *_c (s:A->bool) +_c
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,50,49,55,59,63,85,84,99,117;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS
  (parse_term "((s:A->bool) *_c (d:A->bool)) +_c ((d *_c s) +_c (d *_c d))")),2,50,49,55,59,63,85,84,118;
                (s:A->bool) SUBSET (k:A->bool) /\
                (!(x:A#A) (y:A).
                     (R:(A#A)#A->bool) ((x:A#A),(y:A))
                     ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                         (y:A) IN (s:A->bool)) /\
                (!(x:A#A).
                     (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                (!(y:A).
                     (y:A) IN (s:A->bool)
                     ==> (?!(x:A#A).
                              (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                              (R:(A#A)#A->bool) ((x:A#A),(y:A))))
                ==> (INFINITE:(A->bool)->bool) (s:A->bool)
                ==> (s:A->bool) *_c (d:A->bool) UNION
                    (d:A->bool) *_c (s:A->bool) UNION
                    (d:A->bool) *_c (d:A->bool) =_c
                    (d:A->bool)
                ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [120]
                proof
                  assume (s:A->bool) SUBSET (k:A->bool) /\
                         (!(x:A#A) (y:A).
                              (R:(A#A)#A->bool) ((x:A#A),(y:A))
                              ==> (x:A#A) IN
                                  (s:A->bool) *_c (s:A->bool) /\
                                  (y:A) IN (s:A->bool)) /\
                         (!(x:A#A).
                              (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                              ==> (?!(y:A).
                                       (y:A) IN (s:A->bool) /\
                                       (R:(A#A)#A->bool)
                                       ((x:A#A),(y:A)))) /\
                         (!(y:A).
                              (y:A) IN (s:A->bool)
                              ==> (?!(x:A#A).
                                       (x:A#A) IN
                                       (s:A->bool) *_c (s:A->bool) /\
                                       (R:(A#A)#A->bool)
                                       ((x:A#A),(y:A)))) [121];
                  assume (INFINITE:(A->bool)->bool) (s:A->bool) [122];
                  (!(x:A#A) (y:A).
                       (R:(A#A)#A->bool) ((x:A#A),(y:A))
                       ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                           (y:A) IN (s:A->bool)) /\
                  (!(x:A#A).
                       (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                  (!(y:A).
                       (y:A) IN (s:A->bool)
                       ==> (?!(x:A#A).
                                (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                                (R:(A#A)#A->bool) ((x:A#A),(y:A))))
                  ==> (s:A->bool) SUBSET (k:A->bool)
                  ==> (s:A->bool) *_c (d:A->bool) UNION
                      (d:A->bool) *_c (s:A->bool) UNION
                      (d:A->bool) *_c (d:A->bool) =_c
                      (d:A->bool)
                  ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [123]
                  proof
                    assume (!(x:A#A) (y:A).
                                (R:(A#A)#A->bool) ((x:A#A),(y:A))
                                ==> (x:A#A) IN
                                    (s:A->bool) *_c (s:A->bool) /\
                                    (y:A) IN (s:A->bool)) /\
                           (!(x:A#A).
                                (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                                ==> (?!(y:A).
                                         (y:A) IN (s:A->bool) /\
                                         (R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)))) /\
                           (!(y:A).
                                (y:A) IN (s:A->bool)
                                ==> (?!(x:A#A).
                                         (x:A#A) IN
                                         (s:A->bool) *_c (s:A->bool) /\
                                         (R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)))) [124];
                    assume (s:A->bool) SUBSET (k:A->bool) [125];
                    !(S:(A#A)#A->bool).
                        (!(x:A#A) (y:A).
                             (S:(A#A)#A->bool) ((x:A#A),(y:A))
                             ==> ((x:A#A) IN
                                  (s:A->bool) *_c (d:A->bool) \/
                                  (x:A#A) IN
                                  (d:A->bool) *_c (s:A->bool) \/
                                  (x:A#A) IN
                                  (d:A->bool) *_c (d:A->bool)) /\
                                 (y:A) IN (d:A->bool)) /\
                        (!(x:A#A).
                             (x:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                             (x:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                             (x:A#A) IN (d:A->bool) *_c (d:A->bool)
                             ==> (?!(y:A).
                                      (y:A) IN (d:A->bool) /\
                                      (S:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                        (!(y:A).
                             (y:A) IN (d:A->bool)
                             ==> (?!(x:A#A).
                                      ((x:A#A) IN
                                       (s:A->bool) *_c (d:A->bool) \/
                                       (x:A#A) IN
                                       (d:A->bool) *_c (s:A->bool) \/
                                       (x:A#A) IN
                                       (d:A->bool) *_c (d:A->bool)) /\
                                      (S:(A#A)#A->bool) ((x:A#A),(y:A))))
                        ==> (?(R:(A#A)#A->bool).
                                 (!(x:A#A) (y:A).
                                      (R:(A#A)#A->bool) ((x:A#A),(y:A))
                                      ==> (x:A#A) IN
                                          (k:A->bool) *_c (k:A->bool) /\
                                          (y:A) IN (k:A->bool)) /\
                                 (!(x:A#A).
                                      (x:A#A) IN
                                      (k:A->bool) *_c (k:A->bool)
                                      ==> (?!(y:A).
                                               (y:A) IN (k:A->bool) /\
                                               (R:(A#A)#A->bool)
                                               ((x:A#A),(y:A)))) /\
                                 (!(y:A).
                                      (y:A) IN (k:A->bool)
                                      ==> (?!(x:A#A).
                                               (x:A#A) IN
                                               (k:A->bool) *_c
                                               (k:A->bool) /\
                                               (R:(A#A)#A->bool)
                                               ((x:A#A),(y:A))))) [126]
                    proof
                      let S be (A#A)#A->bool;
                      assume (!(x:A#A) (y:A).
                                  (S:(A#A)#A->bool) ((x:A#A),(y:A))
                                  ==> ((x:A#A) IN
                                       (s:A->bool) *_c (d:A->bool) \/
                                       (x:A#A) IN
                                       (d:A->bool) *_c (s:A->bool) \/
                                       (x:A#A) IN
                                       (d:A->bool) *_c (d:A->bool)) /\
                                      (y:A) IN (d:A->bool)) /\
                             (!(x:A#A).
                                  (x:A#A) IN
                                  (s:A->bool) *_c (d:A->bool) \/
                                  (x:A#A) IN
                                  (d:A->bool) *_c (s:A->bool) \/
                                  (x:A#A) IN
                                  (d:A->bool) *_c (d:A->bool)
                                  ==> (?!(y:A).
                                           (y:A) IN (d:A->bool) /\
                                           (S:(A#A)#A->bool)
                                           ((x:A#A),(y:A)))) /\
                             (!(y:A).
                                  (y:A) IN (d:A->bool)
                                  ==> (?!(x:A#A).
                                           ((x:A#A) IN
                                            (s:A->bool) *_c (d:A->bool) \/
                                            (x:A#A) IN
                                            (d:A->bool) *_c (s:A->bool) \/
                                            (x:A#A) IN
                                            (d:A->bool) *_c (d:A->bool)) /\
                                           (S:(A#A)#A->bool)
                                           ((x:A#A),(y:A)))) [127];
                      (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (x:A) IN (k:A->bool))
                      ==> (!(x:A).
                               (x:A) IN (d:A->bool)
                               ==> (x:A) IN (k:A->bool) /\
                                   ~((x:A) IN (s:A->bool)))
                      ==> (!(x:A).
                               (x:A) IN (s:A->bool) \/
                               (x:A) IN (d:A->bool)
                               ==> (x:A) IN (k:A->bool)) [128]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,55,59,63,84,122,124,127;
                      (s:A->bool) SUBSET (k:A->bool)
                      ==> (d:A->bool) SUBSET
                          (k:A->bool) DIFF (s:A->bool)
                      ==> (s:A->bool) UNION (d:A->bool) SUBSET
                          (k:A->bool) [129]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION; IN_DIFF]),2,55,59,63,84,122,124,127,128;
                      (s:A->bool) UNION (d:A->bool) SUBSET (k:A->bool) [130]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(d:A->bool) SUBSET (k DIFF s)";
  parse_term "(s:A->bool) SUBSET k"]),2,55,59,63,85,84,122,125,124,127,129;
                      (!(p1:A) (p2:A) (y:A).
                           (S:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))
                           ==> ((p1:A) IN (s:A->bool) /\
                                (p2:A) IN (d:A->bool) \/
                                (p1:A) IN (d:A->bool) /\
                                (p2:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool) /\
                                (p2:A) IN (d:A->bool)) /\
                               (y:A) IN (d:A->bool)) /\
                      (!(p1:A) (p2:A).
                           (p1:A) IN (s:A->bool) /\
                           (p2:A) IN (d:A->bool) \/
                           (p1:A) IN (d:A->bool) /\
                           (p2:A) IN (s:A->bool) \/
                           (p1:A) IN (d:A->bool) /\
                           (p2:A) IN (d:A->bool)
                           ==> (?(y:A).
                                    (y:A) IN (d:A->bool) /\
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))) /\
                               (!(y:A) (x':A).
                                    ((y:A) IN (d:A->bool) /\
                                     (S:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A))) /\
                                    (x':A) IN (d:A->bool) /\
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(x':A))
                                    ==> (y:A) = (x':A))) /\
                      (!(y:A).
                           (y:A) IN (d:A->bool)
                           ==> (?(p1:A) (p2:A).
                                    ((p1:A) IN (s:A->bool) /\
                                     (p2:A) IN (d:A->bool) \/
                                     (p1:A) IN (d:A->bool) /\
                                     (p2:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool) /\
                                     (p2:A) IN (d:A->bool)) /\
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))) /\
                               (!(p1:A) (p2:A) (p1':A) (p2':A).
                                    (((p1:A) IN (s:A->bool) /\
                                      (p2:A) IN (d:A->bool) \/
                                      (p1:A) IN (d:A->bool) /\
                                      (p2:A) IN (s:A->bool) \/
                                      (p1:A) IN (d:A->bool) /\
                                      (p2:A) IN (d:A->bool)) /\
                                     (S:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A))) /\
                                    ((p1':A) IN (s:A->bool) /\
                                     (p2':A) IN (d:A->bool) \/
                                     (p1':A) IN (d:A->bool) /\
                                     (p2':A) IN (s:A->bool) \/
                                     (p1':A) IN (d:A->bool) /\
                                     (p2':A) IN (d:A->bool)) /\
                                    (S:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A))
                                    ==> (p1:A) = (p1':A) /\
                                        (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (s:A->bool)) /\
                                   (y:A) IN (s:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (s:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (s:A->bool) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (s:A->bool)) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (x:A) IN (k:A->bool))
                      ==> (!(x:A).
                               (x:A) IN (d:A->bool)
                               ==> (x:A) IN (k:A->bool) /\
                                   ~((x:A) IN (s:A->bool)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A)) \/
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((y:A) IN (s:A->bool) \/
                                    (y:A) IN (d:A->bool))) /\
                          (!(p1:A) (p2:A).
                               ((p1:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool)) /\
                               ((p2:A) IN (s:A->bool) \/
                                (p2:A) IN (d:A->bool))
                               ==> (?(y:A).
                                        ((y:A) IN (s:A->bool) \/
                                         (y:A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(y:A) (x':A).
                                        (((y:A) IN (s:A->bool) \/
                                          (y:A) IN (d:A->bool)) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        ((x':A) IN (s:A->bool) \/
                                         (x':A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool) \/
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        (((p1:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool)) /\
                                         ((p2:A) IN (s:A->bool) \/
                                          (p2:A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        ((((p1:A) IN (s:A->bool) \/
                                           (p1:A) IN (d:A->bool)) /\
                                          ((p2:A) IN (s:A->bool) \/
                                           (p2:A) IN (d:A->bool))) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        (((p1':A) IN (s:A->bool) \/
                                          (p1':A) IN (d:A->bool)) /\
                                         ((p2':A) IN (s:A->bool) \/
                                          (p2':A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A))) [131]
                      proof
                        assume (!(p1:A) (p2:A) (y:A).
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))
                                    ==> ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (d:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (s:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (d:A->bool)) /\
                                        (y:A) IN (d:A->bool)) /\
                               (!(p1:A) (p2:A).
                                    (p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (d:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (s:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (d:A->bool)
                                    ==> (?(y:A).
                                             (y:A) IN (d:A->bool) /\
                                             (S:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(y:A))) /\
                                        (!(y:A) (x':A).
                                             ((y:A) IN (d:A->bool) /\
                                              (S:(A#A)#A->bool)
                                              (((p1:A),(p2:A)),(y:A))) /\
                                             (x':A) IN (d:A->bool) /\
                                             (S:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(x':A))
                                             ==> (y:A) = (x':A))) /\
                               (!(y:A).
                                    (y:A) IN (d:A->bool)
                                    ==> (?(p1:A) (p2:A).
                                             ((p1:A) IN (s:A->bool) /\
                                              (p2:A) IN (d:A->bool) \/
                                              (p1:A) IN (d:A->bool) /\
                                              (p2:A) IN (s:A->bool) \/
                                              (p1:A) IN (d:A->bool) /\
                                              (p2:A) IN (d:A->bool)) /\
                                             (S:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(y:A))) /\
                                        (!(p1:A) (p2:A) (p1':A) (p2':A).
                                             (((p1:A) IN (s:A->bool) /\
                                               (p2:A) IN (d:A->bool) \/
                                               (p1:A) IN (d:A->bool) /\
                                               (p2:A) IN (s:A->bool) \/
                                               (p1:A) IN (d:A->bool) /\
                                               (p2:A) IN (d:A->bool)) /\
                                              (S:(A#A)#A->bool)
                                              (((p1:A),(p2:A)),(y:A))) /\
                                             ((p1':A) IN (s:A->bool) /\
                                              (p2':A) IN (d:A->bool) \/
                                              (p1':A) IN (d:A->bool) /\
                                              (p2':A) IN (s:A->bool) \/
                                              (p1':A) IN (d:A->bool) /\
                                              (p2':A) IN (d:A->bool)) /\
                                             (S:(A#A)#A->bool)
                                             (((p1':A),(p2':A)),(y:A))
                                             ==> (p1:A) = (p1':A) /\
                                                 (p2:A) = (p2':A))) [132];
                        assume (!(p1:A) (p2:A) (y:A).
                                    (R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))
                                    ==> ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (s:A->bool)) /\
                                        (y:A) IN (s:A->bool)) /\
                               (!(p1:A) (p2:A).
                                    (p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (s:A->bool)
                                    ==> (?(y:A).
                                             (y:A) IN (s:A->bool) /\
                                             (R:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(y:A))) /\
                                        (!(y:A) (x':A).
                                             ((y:A) IN (s:A->bool) /\
                                              (R:(A#A)#A->bool)
                                              (((p1:A),(p2:A)),(y:A))) /\
                                             (x':A) IN (s:A->bool) /\
                                             (R:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(x':A))
                                             ==> (y:A) = (x':A))) /\
                               (!(y:A).
                                    (y:A) IN (s:A->bool)
                                    ==> (?(p1:A) (p2:A).
                                             ((p1:A) IN (s:A->bool) /\
                                              (p2:A) IN (s:A->bool)) /\
                                             (R:(A#A)#A->bool)
                                             (((p1:A),(p2:A)),(y:A))) /\
                                        (!(p1:A) (p2:A) (p1':A) (p2':A).
                                             (((p1:A) IN (s:A->bool) /\
                                               (p2:A) IN (s:A->bool)) /\
                                              (R:(A#A)#A->bool)
                                              (((p1:A),(p2:A)),(y:A))) /\
                                             ((p1':A) IN (s:A->bool) /\
                                              (p2':A) IN (s:A->bool)) /\
                                             (R:(A#A)#A->bool)
                                             (((p1':A),(p2':A)),(y:A))
                                             ==> (p1:A) = (p1':A) /\
                                                 (p2:A) = (p2':A))) [133];
                        assume !(x:A).
                                   (x:A) IN (s:A->bool)
                                   ==> (x:A) IN (k:A->bool) [134];
                        assume !(x:A).
                                   (x:A) IN (d:A->bool)
                                   ==> (x:A) IN (k:A->bool) /\
                                       ~((x:A) IN (s:A->bool)) [135];
                        !(p1:A) (p2:A) (y:A).
                            (R:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A)) \/
                            (S:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))
                            ==> (((p1:A) IN (s:A->bool) \/
                                  (p1:A) IN (d:A->bool)) /\
                                 ((p2:A) IN (s:A->bool) \/
                                  (p2:A) IN (d:A->bool))) /\
                                ((y:A) IN (s:A->bool) \/
                                 (y:A) IN (d:A->bool)) [136]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),135,134,133,132;
                        !(p1:A) (p2:A).
                            ((p1:A) IN (s:A->bool) \/
                             (p1:A) IN (d:A->bool)) /\
                            ((p2:A) IN (s:A->bool) \/
                             (p2:A) IN (d:A->bool))
                            ==> (?(y:A).
                                     ((y:A) IN (s:A->bool) \/
                                      (y:A) IN (d:A->bool)) /\
                                     ((R:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(y:A)) \/
                                      (S:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(y:A)))) /\
                                (!(y:A) (x':A).
                                     (((y:A) IN (s:A->bool) \/
                                       (y:A) IN (d:A->bool)) /\
                                      ((R:(A#A)#A->bool)
                                       (((p1:A),(p2:A)),(y:A)) \/
                                       (S:(A#A)#A->bool)
                                       (((p1:A),(p2:A)),(y:A)))) /\
                                     ((x':A) IN (s:A->bool) \/
                                      (x':A) IN (d:A->bool)) /\
                                     ((R:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(x':A)) \/
                                      (S:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(x':A)))
                                     ==> (y:A) = (x':A)) [137]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),135,134,133,132;
                        !(y:A).
                            (y:A) IN (s:A->bool) \/
                            (y:A) IN (d:A->bool)
                            ==> (?(p1:A) (p2:A).
                                     (((p1:A) IN (s:A->bool) \/
                                       (p1:A) IN (d:A->bool)) /\
                                      ((p2:A) IN (s:A->bool) \/
                                       (p2:A) IN (d:A->bool))) /\
                                     ((R:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(y:A)) \/
                                      (S:(A#A)#A->bool)
                                      (((p1:A),(p2:A)),(y:A)))) /\
                                (!(p1:A) (p2:A) (p1':A) (p2':A).
                                     ((((p1:A) IN (s:A->bool) \/
                                        (p1:A) IN (d:A->bool)) /\
                                       ((p2:A) IN (s:A->bool) \/
                                        (p2:A) IN (d:A->bool))) /\
                                      ((R:(A#A)#A->bool)
                                       (((p1:A),(p2:A)),(y:A)) \/
                                       (S:(A#A)#A->bool)
                                       (((p1:A),(p2:A)),(y:A)))) /\
                                     (((p1':A) IN (s:A->bool) \/
                                       (p1':A) IN (d:A->bool)) /\
                                      ((p2':A) IN (s:A->bool) \/
                                       (p2':A) IN (d:A->bool))) /\
                                     ((R:(A#A)#A->bool)
                                      (((p1':A),(p2':A)),(y:A)) \/
                                      (S:(A#A)#A->bool)
                                      (((p1':A),(p2':A)),(y:A)))
                                     ==> (p1:A) = (p1':A) /\
                                         (p2:A) = (p2':A)) [138]
                        proof
                          let y be A;
                          (y:A) IN (s:A->bool)
                          ==> (?(p1:A) (p2:A).
                                   (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)))) /\
                              (!(p1:A) (p2:A) (p1':A) (p2':A).
                                   ((((p1:A) IN (s:A->bool) \/
                                      (p1:A) IN (d:A->bool)) /\
                                     ((p2:A) IN (s:A->bool) \/
                                      (p2:A) IN (d:A->bool))) /\
                                    ((R:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)) \/
                                     (S:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)))) /\
                                   (((p1':A) IN (s:A->bool) \/
                                     (p1':A) IN (d:A->bool)) /\
                                    ((p2':A) IN (s:A->bool) \/
                                     (p2':A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)))
                                   ==> (p1:A) = (p1':A) /\
                                       (p2:A) = (p2':A)) [139]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),135,134,133,132;
                          (?(p1:A) (p2:A).
                               ((p1:A) IN (s:A->bool) /\
                                (p2:A) IN (d:A->bool) \/
                                (p1:A) IN (d:A->bool) /\
                                (p2:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool) /\
                                (p2:A) IN (d:A->bool)) /\
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))) /\
                          (!(p1:A) (p2:A) (p1':A) (p2':A).
                               (((p1:A) IN (s:A->bool) /\
                                 (p2:A) IN (d:A->bool) \/
                                 (p1:A) IN (d:A->bool) /\
                                 (p2:A) IN (s:A->bool) \/
                                 (p1:A) IN (d:A->bool) /\
                                 (p2:A) IN (d:A->bool)) /\
                                (S:(A#A)#A->bool)
                                (((p1:A),(p2:A)),(y:A))) /\
                               ((p1':A) IN (s:A->bool) /\
                                (p2':A) IN (d:A->bool) \/
                                (p1':A) IN (d:A->bool) /\
                                (p2':A) IN (s:A->bool) \/
                                (p1':A) IN (d:A->bool) /\
                                (p2':A) IN (d:A->bool)) /\
                               (S:(A#A)#A->bool)
                               (((p1':A),(p2':A)),(y:A))
                               ==> (p1:A) = (p1':A) /\ (p2:A) = (p2':A))
                          ==> (?(p1:A) (p2:A).
                                   (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)))) [140]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),135,134,133,132;
                          (y:A) IN (d:A->bool)
                          ==> (?(p1:A) (p2:A).
                                   (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)))) [141]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     FIRST_ASSUM ((o) ((o) ((o) MP_TAC (C MATCH_MP th)) last) CONJUNCTS))),135,134,133,132,140;
                          (y:A) IN (d:A->bool)
                          ==> (!(p1:A) (p2:A) (p1':A) (p2':A).
                                   ((((p1:A) IN (s:A->bool) \/
                                      (p1:A) IN (d:A->bool)) /\
                                     ((p2:A) IN (s:A->bool) \/
                                      (p2:A) IN (d:A->bool))) /\
                                    ((R:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)) \/
                                     (S:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)))) /\
                                   (((p1':A) IN (s:A->bool) \/
                                     (p1':A) IN (d:A->bool)) /\
                                    ((p2':A) IN (s:A->bool) \/
                                     (p2':A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)))
                                   ==> (p1:A) = (p1':A) /\
                                       (p2:A) = (p2':A)) [142]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),135,134,133,132;
                          (y:A) IN (d:A->bool)
                          ==> (?(p1:A) (p2:A).
                                   (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A)))) /\
                              (!(p1:A) (p2:A) (p1':A) (p2':A).
                                   ((((p1:A) IN (s:A->bool) \/
                                      (p1:A) IN (d:A->bool)) /\
                                     ((p2:A) IN (s:A->bool) \/
                                      (p2:A) IN (d:A->bool))) /\
                                    ((R:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)) \/
                                     (S:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A)))) /\
                                   (((p1':A) IN (s:A->bool) \/
                                     (p1':A) IN (d:A->bool)) /\
                                    ((p2':A) IN (s:A->bool) \/
                                     (p2':A) IN (d:A->bool))) /\
                                   ((R:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)) \/
                                    (S:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A)))
                                   ==> (p1:A) = (p1':A) /\
                                       (p2:A) = (p2':A)) [143]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th))),135,134,133,132,141,142;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),135,134,133,132,139,143;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT CONJ_TAC),135,134,133,132,136,137,138;
                      (!(x:A).
                           (x:A) IN (d:A->bool)
                           ==> (x:A) IN (k:A->bool) /\
                               ~((x:A) IN (s:A->bool)))
                      ==> (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (x:A) IN (k:A->bool))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (s:A->bool)) /\
                                   (y:A) IN (s:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (s:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (s:A->bool) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (s:A->bool)) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (d:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (s:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (d:A->bool)) /\
                                   (y:A) IN (d:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (d:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (s:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (d:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (d:A->bool) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (d:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (s:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (d:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (d:A->bool)) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (d:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (s:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A)) \/
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((y:A) IN (s:A->bool) \/
                                    (y:A) IN (d:A->bool))) /\
                          (!(p1:A) (p2:A).
                               ((p1:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool)) /\
                               ((p2:A) IN (s:A->bool) \/
                                (p2:A) IN (d:A->bool))
                               ==> (?(y:A).
                                        ((y:A) IN (s:A->bool) \/
                                         (y:A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(y:A) (x':A).
                                        (((y:A) IN (s:A->bool) \/
                                          (y:A) IN (d:A->bool)) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        ((x':A) IN (s:A->bool) \/
                                         (x':A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool) \/
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        (((p1:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool)) /\
                                         ((p2:A) IN (s:A->bool) \/
                                          (p2:A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        ((((p1:A) IN (s:A->bool) \/
                                           (p1:A) IN (d:A->bool)) /\
                                          ((p2:A) IN (s:A->bool) \/
                                           (p2:A) IN (d:A->bool))) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        (((p1':A) IN (s:A->bool) \/
                                          (p1':A) IN (d:A->bool)) /\
                                         ((p2':A) IN (s:A->bool) \/
                                          (p2':A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A))) [144]
                        by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),131;
                      (d:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool)
                      ==> (s:A->bool) SUBSET (k:A->bool)
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (s:A->bool)) /\
                                   (y:A) IN (s:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (s:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (s:A->bool) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (s:A->bool) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (s:A->bool)) /\
                                         (R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (s:A->bool)) /\
                                        (R:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (d:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (s:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (d:A->bool)) /\
                                   (y:A) IN (d:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (d:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (s:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (d:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (d:A->bool) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (d:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (s:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (d:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (d:A->bool)) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (d:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (s:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A)) \/
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((y:A) IN (s:A->bool) \/
                                    (y:A) IN (d:A->bool))) /\
                          (!(p1:A) (p2:A).
                               ((p1:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool)) /\
                               ((p2:A) IN (s:A->bool) \/
                                (p2:A) IN (d:A->bool))
                               ==> (?(y:A).
                                        ((y:A) IN (s:A->bool) \/
                                         (y:A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(y:A) (x':A).
                                        (((y:A) IN (s:A->bool) \/
                                          (y:A) IN (d:A->bool)) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        ((x':A) IN (s:A->bool) \/
                                         (x':A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool) \/
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        (((p1:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool)) /\
                                         ((p2:A) IN (s:A->bool) \/
                                          (p2:A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        ((((p1:A) IN (s:A->bool) \/
                                           (p1:A) IN (d:A->bool)) /\
                                          ((p2:A) IN (s:A->bool) \/
                                           (p2:A) IN (d:A->bool))) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        (((p1':A) IN (s:A->bool) \/
                                          (p1':A) IN (d:A->bool)) /\
                                         ((p2':A) IN (s:A->bool) \/
                                          (p2':A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A))) [145]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; EXTENSION; NOT_IN_EMPTY; IN_INTER; IN_DIFF]),2,55,59,63,84,122,144;
                      (!(p1:A) (p2:A) (y:A).
                           (R:(A#A)#A->bool) (((p1:A),(p2:A)),(y:A))
                           ==> ((p1:A) IN (s:A->bool) /\
                                (p2:A) IN (s:A->bool)) /\
                               (y:A) IN (s:A->bool)) /\
                      (!(p1:A) (p2:A).
                           (p1:A) IN (s:A->bool) /\
                           (p2:A) IN (s:A->bool)
                           ==> (?(y:A).
                                    (y:A) IN (s:A->bool) /\
                                    (R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))) /\
                               (!(y:A) (x':A).
                                    ((y:A) IN (s:A->bool) /\
                                     (R:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A))) /\
                                    (x':A) IN (s:A->bool) /\
                                    (R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(x':A))
                                    ==> (y:A) = (x':A))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool)
                           ==> (?(p1:A) (p2:A).
                                    ((p1:A) IN (s:A->bool) /\
                                     (p2:A) IN (s:A->bool)) /\
                                    (R:(A#A)#A->bool)
                                    (((p1:A),(p2:A)),(y:A))) /\
                               (!(p1:A) (p2:A) (p1':A) (p2':A).
                                    (((p1:A) IN (s:A->bool) /\
                                      (p2:A) IN (s:A->bool)) /\
                                     (R:(A#A)#A->bool)
                                     (((p1:A),(p2:A)),(y:A))) /\
                                    ((p1':A) IN (s:A->bool) /\
                                     (p2':A) IN (s:A->bool)) /\
                                    (R:(A#A)#A->bool)
                                    (((p1':A),(p2':A)),(y:A))
                                    ==> (p1:A) = (p1':A) /\
                                        (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> ((p1:A) IN (s:A->bool) /\
                                    (p2:A) IN (d:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (s:A->bool) \/
                                    (p1:A) IN (d:A->bool) /\
                                    (p2:A) IN (d:A->bool)) /\
                                   (y:A) IN (d:A->bool)) /\
                          (!(p1:A) (p2:A).
                               (p1:A) IN (s:A->bool) /\
                               (p2:A) IN (d:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (s:A->bool) \/
                               (p1:A) IN (d:A->bool) /\
                               (p2:A) IN (d:A->bool)
                               ==> (?(y:A).
                                        (y:A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(y:A) (x':A).
                                        ((y:A) IN (d:A->bool) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        (x':A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(x':A))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        ((p1:A) IN (s:A->bool) /\
                                         (p2:A) IN (d:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (s:A->bool) \/
                                         (p1:A) IN (d:A->bool) /\
                                         (p2:A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1:A),(p2:A)),(y:A))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        (((p1:A) IN (s:A->bool) /\
                                          (p2:A) IN (d:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool) /\
                                          (p2:A) IN (d:A->bool)) /\
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A))) /\
                                        ((p1':A) IN (s:A->bool) /\
                                         (p2':A) IN (d:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (s:A->bool) \/
                                         (p1':A) IN (d:A->bool) /\
                                         (p2':A) IN (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        (((p1':A),(p2':A)),(y:A))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A)))
                      ==> (!(p1:A) (p2:A) (y:A).
                               (R:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A)) \/
                               (S:(A#A)#A->bool)
                               (((p1:A),(p2:A)),(y:A))
                               ==> (((p1:A) IN (s:A->bool) \/
                                     (p1:A) IN (d:A->bool)) /\
                                    ((p2:A) IN (s:A->bool) \/
                                     (p2:A) IN (d:A->bool))) /\
                                   ((y:A) IN (s:A->bool) \/
                                    (y:A) IN (d:A->bool))) /\
                          (!(p1:A) (p2:A).
                               ((p1:A) IN (s:A->bool) \/
                                (p1:A) IN (d:A->bool)) /\
                               ((p2:A) IN (s:A->bool) \/
                                (p2:A) IN (d:A->bool))
                               ==> (?(y:A).
                                        ((y:A) IN (s:A->bool) \/
                                         (y:A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(y:A) (x':A).
                                        (((y:A) IN (s:A->bool) \/
                                          (y:A) IN (d:A->bool)) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        ((x':A) IN (s:A->bool) \/
                                         (x':A) IN (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(x':A)))
                                        ==> (y:A) = (x':A))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool) \/
                               (y:A) IN (d:A->bool)
                               ==> (?(p1:A) (p2:A).
                                        (((p1:A) IN (s:A->bool) \/
                                          (p1:A) IN (d:A->bool)) /\
                                         ((p2:A) IN (s:A->bool) \/
                                          (p2:A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1:A),(p2:A)),(y:A)))) /\
                                   (!(p1:A) (p2:A) (p1':A) 
                                        (p2':A).
                                        ((((p1:A) IN (s:A->bool) \/
                                           (p1:A) IN (d:A->bool)) /\
                                          ((p2:A) IN (s:A->bool) \/
                                           (p2:A) IN (d:A->bool))) /\
                                         ((R:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)) \/
                                          (S:(A#A)#A->bool)
                                          (((p1:A),(p2:A)),(y:A)))) /\
                                        (((p1':A) IN (s:A->bool) \/
                                          (p1':A) IN (d:A->bool)) /\
                                         ((p2':A) IN (s:A->bool) \/
                                          (p2':A) IN (d:A->bool))) /\
                                        ((R:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         (((p1':A),(p2':A)),(y:A)))
                                        ==> (p1:A) = (p1':A) /\
                                            (p2:A) = (p2':A))) [146]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(s:A->bool) SUBSET k";
  parse_term "(d:A->bool) SUBSET (k DIFF s)"]),2,55,59,63,85,84,122,125,145;
                      (!(x:A#A) (y:A).
                           (R:(A#A)#A->bool) ((x:A#A),(y:A))
                           ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                               (y:A) IN (s:A->bool)) /\
                      (!(x:A#A).
                           (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                           ==> (?!(y:A).
                                    (y:A) IN (s:A->bool) /\
                                    (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool)
                           ==> (?!(x:A#A).
                                    (x:A#A) IN
                                    (s:A->bool) *_c (s:A->bool) /\
                                    (R:(A#A)#A->bool) ((x:A#A),(y:A))))
                      ==> (!(x:A#A) (y:A).
                               (S:(A#A)#A->bool) ((x:A#A),(y:A))
                               ==> ((x:A#A) IN
                                    (s:A->bool) *_c (d:A->bool) \/
                                    (x:A#A) IN
                                    (d:A->bool) *_c (s:A->bool) \/
                                    (x:A#A) IN
                                    (d:A->bool) *_c (d:A->bool)) /\
                                   (y:A) IN (d:A->bool)) /\
                          (!(x:A#A).
                               (x:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                               (x:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                               (x:A#A) IN (d:A->bool) *_c (d:A->bool)
                               ==> (?!(y:A).
                                        (y:A) IN (d:A->bool) /\
                                        (S:(A#A)#A->bool)
                                        ((x:A#A),(y:A)))) /\
                          (!(y:A).
                               (y:A) IN (d:A->bool)
                               ==> (?!(x:A#A).
                                        ((x:A#A) IN
                                         (s:A->bool) *_c (d:A->bool) \/
                                         (x:A#A) IN
                                         (d:A->bool) *_c (s:A->bool) \/
                                         (x:A#A) IN
                                         (d:A->bool) *_c (d:A->bool)) /\
                                        (S:(A#A)#A->bool)
                                        ((x:A#A),(y:A))))
                      ==> (!(x:A#A) (y:A).
                               (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                               (S:(A#A)#A->bool) ((x:A#A),(y:A))
                               ==> (x:A#A) IN
                                   ((s:A->bool) UNION (d:A->bool)) *_c
                                   ((s:A->bool) UNION (d:A->bool)) /\
                                   (y:A) IN
                                   (s:A->bool) UNION (d:A->bool)) /\
                          (!(x:A#A).
                               (x:A#A) IN
                               ((s:A->bool) UNION (d:A->bool)) *_c
                               ((s:A->bool) UNION (d:A->bool))
                               ==> (?!(y:A).
                                        (y:A) IN
                                        (s:A->bool) UNION (d:A->bool) /\
                                        ((R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         ((x:A#A),(y:A))))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool) UNION (d:A->bool)
                               ==> (?!(x:A#A).
                                        (x:A#A) IN
                                        ((s:A->bool) UNION (d:A->bool)) *_c
                                        ((s:A->bool) UNION (d:A->bool)) /\
                                        ((R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         ((x:A#A),(y:A))))) [147] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [FORALL_PAIR_THM;
  EXISTS_UNIQUE_THM;
  EXISTS_PAIR_THM;
  IN_CARD_MUL;
  IN_UNION;
  PAIR_EQ]),2,55,59,63,85,84,122,125,146;
                      (!(x:A#A) (y:A).
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                           (S:(A#A)#A->bool) ((x:A#A),(y:A))
                           ==> (x:A#A) IN
                               ((s:A->bool) UNION (d:A->bool)) *_c
                               ((s:A->bool) UNION (d:A->bool)) /\
                               (y:A) IN (s:A->bool) UNION (d:A->bool)) /\
                      (!(x:A#A).
                           (x:A#A) IN
                           ((s:A->bool) UNION (d:A->bool)) *_c
                           ((s:A->bool) UNION (d:A->bool))
                           ==> (?!(y:A).
                                    (y:A) IN
                                    (s:A->bool) UNION (d:A->bool) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool) UNION (d:A->bool)
                           ==> (?!(x:A#A).
                                    (x:A#A) IN
                                    ((s:A->bool) UNION (d:A->bool)) *_c
                                    ((s:A->bool) UNION (d:A->bool)) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) [148]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_conj)) concl))),2,55,59,63,85,84,122,125,124,127,147;
                      (s:A->bool) UNION (d:A->bool) SUBSET (k:A->bool) /\
                      (!(x:A#A) (y:A).
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                           (S:(A#A)#A->bool) ((x:A#A),(y:A))
                           ==> (x:A#A) IN
                               ((s:A->bool) UNION (d:A->bool)) *_c
                               ((s:A->bool) UNION (d:A->bool)) /\
                               (y:A) IN (s:A->bool) UNION (d:A->bool)) /\
                      (!(x:A#A).
                           (x:A#A) IN
                           ((s:A->bool) UNION (d:A->bool)) *_c
                           ((s:A->bool) UNION (d:A->bool))
                           ==> (?!(y:A).
                                    (y:A) IN
                                    (s:A->bool) UNION (d:A->bool) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool) UNION (d:A->bool)
                           ==> (?!(x:A#A).
                                    (x:A#A) IN
                                    ((s:A->bool) UNION (d:A->bool)) *_c
                                    ((s:A->bool) UNION (d:A->bool)) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) [149]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,55,59,63,85,84,122,125,124,127,130,148;
                      (~(FINITE:(A->bool)->bool) (s:A->bool) \/
                       ~(FINITE:(A->bool)->bool) (d:A->bool)) /\
                      (s:A->bool) UNION (d:A->bool) SUBSET (k:A->bool) /\
                      (!(x:A#A) (y:A).
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                           (S:(A#A)#A->bool) ((x:A#A),(y:A))
                           ==> (x:A#A) IN
                               ((s:A->bool) UNION (d:A->bool)) *_c
                               ((s:A->bool) UNION (d:A->bool)) /\
                               (y:A) IN (s:A->bool) UNION (d:A->bool)) /\
                      (!(x:A#A).
                           (x:A#A) IN
                           ((s:A->bool) UNION (d:A->bool)) *_c
                           ((s:A->bool) UNION (d:A->bool))
                           ==> (?!(y:A).
                                    (y:A) IN
                                    (s:A->bool) UNION (d:A->bool) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool) UNION (d:A->bool)
                           ==> (?!(x:A#A).
                                    (x:A#A) IN
                                    ((s:A->bool) UNION (d:A->bool)) *_c
                                    ((s:A->bool) UNION (d:A->bool)) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) [150]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INFINITE]),2,55,59,63,85,84,122,125,124,127,149;
                      (INFINITE:(A->bool)->bool)
                      ((s:A->bool) UNION (d:A->bool)) /\
                      (s:A->bool) UNION (d:A->bool) SUBSET (k:A->bool) /\
                      (!(x:A#A) (y:A).
                           (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                           (S:(A#A)#A->bool) ((x:A#A),(y:A))
                           ==> (x:A#A) IN
                               ((s:A->bool) UNION (d:A->bool)) *_c
                               ((s:A->bool) UNION (d:A->bool)) /\
                               (y:A) IN (s:A->bool) UNION (d:A->bool)) /\
                      (!(x:A#A).
                           (x:A#A) IN
                           ((s:A->bool) UNION (d:A->bool)) *_c
                           ((s:A->bool) UNION (d:A->bool))
                           ==> (?!(y:A).
                                    (y:A) IN
                                    (s:A->bool) UNION (d:A->bool) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) /\
                      (!(y:A).
                           (y:A) IN (s:A->bool) UNION (d:A->bool)
                           ==> (?!(x:A#A).
                                    (x:A#A) IN
                                    ((s:A->bool) UNION (d:A->bool)) *_c
                                    ((s:A->bool) UNION (d:A->bool)) /\
                                    ((R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                     (S:(A#A)#A->bool) ((x:A#A),(y:A))))) [151]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE; FINITE_UNION; DE_MORGAN_THM]),2,55,59,63,85,84,122,125,124,127,150;
                      ?(s:A->bool).
                          (INFINITE:(A->bool)->bool) (s:A->bool) /\
                          (s:A->bool) SUBSET (k:A->bool) /\
                          (!(x:A#A) (y:A).
                               (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                               (S:(A#A)#A->bool) ((x:A#A),(y:A))
                               ==> (x:A#A) IN
                                   (s:A->bool) *_c (s:A->bool) /\
                                   (y:A) IN (s:A->bool)) /\
                          (!(x:A#A).
                               (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                               ==> (?!(y:A).
                                        (y:A) IN (s:A->bool) /\
                                        ((R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         ((x:A#A),(y:A))))) /\
                          (!(y:A).
                               (y:A) IN (s:A->bool)
                               ==> (?!(x:A#A).
                                        (x:A#A) IN
                                        (s:A->bool) *_c (s:A->bool) /\
                                        ((R:(A#A)#A->bool)
                                         ((x:A#A),(y:A)) \/
                                         (S:(A#A)#A->bool)
                                         ((x:A#A),(y:A))))) [152]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(s:A->bool) UNION d")),2,55,59,63,85,84,122,125,124,127,151;
                      (R:(A#A)#A->bool) SUBSET
                      (\(x:(A#A)#A).
                           (R:(A#A)#A->bool) (x:(A#A)#A) \/
                           (S:(A#A)#A->bool) (x:(A#A)#A)) [153]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; IN]),2,55,59,63,85,84,122,125,124,127;
                      (INFINITE:(A->bool)->bool) (d:A->bool) [154]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_INFINITE_CONG]),2,55,59,63,85,84,122,125,124,127;
                      (FINITE:(A->bool)->bool) (d:A->bool) =
                      (FINITE:(A->bool)->bool) {}
                      ==> (F:bool) [155]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_RULES; GSYM INFINITE]),2,55,59,63,85,84,122,125,124,127,154;
                      ~((d:A->bool) = {}) [156]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "FINITE:(A->bool)->bool")))),2,55,59,63,85,84,122,125,124,127,155;
                      !(a:A).
                          (a:A) IN (d:A->bool)
                          ==> ~((R:(A#A)#A->bool) =
                                (\(x:(A#A)#A).
                                     (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                     (S:(A#A)#A->bool) (x:(A#A)#A))) [157]
                      proof
                        let a be A;
                        assume (a:A) IN (d:A->bool) [158];
                        !(b:A#A).
                            (S:(A#A)#A->bool) ((b:A#A),(a:A))
                            ==> (b:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                                (b:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                                (b:A#A) IN (d:A->bool) *_c (d:A->bool)
                            ==> ~((R:(A#A)#A->bool) =
                                  (\(x:(A#A)#A).
                                       (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                       (S:(A#A)#A->bool) (x:(A#A)#A))) [159]
                        proof
                          let b be A#A;
                          assume (S:(A#A)#A->bool) ((b:A#A),(a:A)) [160];
                          assume (b:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                                 (b:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                                 (b:A#A) IN (d:A->bool) *_c (d:A->bool) [161];
                          (!(x:A).
                               (x:A) IN (d:A->bool)
                               ==> (x:A) IN (k:A->bool) /\
                                   ~((x:A) IN (s:A->bool)))
                          ==> (a:A) IN (d:A->bool)
                          ==> ~((a:A) IN (s:A->bool)) [162]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,55,59,63,84,122,125,124,127,161,160;
                          (d:A->bool) SUBSET
                          (k:A->bool) DIFF (s:A->bool)
                          ==> (a:A) IN (d:A->bool)
                          ==> (a:A) IN (s:A->bool)
                          ==> (F:bool) [163]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_DIFF]),2,55,59,63,84,122,125,124,127,161,160,162;
                          (a:A) IN (s:A->bool) ==> (F:bool) [164]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "a:A IN d"; parse_term "(d:A->bool) SUBSET (k DIFF s)"]),2,55,59,63,85,84,122,125,124,127,158,161,160,163;
                          ~(R:(A#A)#A->bool) ((b:A#A),(a:A)) [165]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     FIRST_ASSUM ((o) ((o) ((o) MP_TAC CONJUNCT2) (C MATCH_MP th)) CONJUNCT1))),2,55,59,63,85,84,122,125,124,127,158,161,160,164;
                          ~(((b:A#A),(a:A) IN (R:(A#A)#A->bool)) =
                            ((b:A#A),(a:A) IN
                             (\(x:(A#A)#A).
                                  (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                  (S:(A#A)#A->bool) (x:(A#A)#A)))) [166]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN]),2,55,59,63,85,84,122,125,124,127,158,161,160,165;
                          ?(x:(A#A)#A).
                              ~(((x:(A#A)#A) IN (R:(A#A)#A->bool)) =
                                ((x:(A#A)#A) IN
                                 (\(x':(A#A)#A).
                                      (R:(A#A)#A->bool) (x':(A#A)#A) \/
                                      (S:(A#A)#A->bool) (x':(A#A)#A)))) [167]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(b:A#A,a:A)")),2,55,59,63,85,84,122,125,124,127,158,161,160,166;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_FORALL_THM]),2,55,59,63,85,84,122,125,124,127,158,161,160,167;
                        (?(x:A#A).
                             ((x:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (d:A->bool)) /\
                             (S:(A#A)#A->bool) ((x:A#A),(a:A)))
                        ==> ~((R:(A#A)#A->bool) =
                              (\(x:(A#A)#A).
                                   (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                   (S:(A#A)#A->bool) (x:(A#A)#A))) [168]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A#A") (CONJUNCTS_THEN ASSUME_TAC))),2,55,59,63,85,84,122,125,124,127,158,159;
                        (?!(x:A#A).
                             ((x:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (d:A->bool)) /\
                             (S:(A#A)#A->bool) ((x:A#A),(a:A)))
                        ==> ~((R:(A#A)#A->bool) =
                              (\(x:(A#A)#A).
                                   (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                   (S:(A#A)#A->bool) (x:(A#A)#A))) [169]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC EXISTENCE)),2,55,59,63,85,84,122,125,124,127,158,168;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "a:A IN d")))) last)
     CONJUNCTS)),2,55,59,63,85,84,122,125,124,127,158,169;
                      (?(x:A). (x:A) IN (d:A->bool))
                      ==> ~((R:(A#A)#A->bool) =
                            (\(x:(A#A)#A).
                                 (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                 (S:(A#A)#A->bool) (x:(A#A)#A))) [170]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),2,55,59,63,85,84,122,125,124,127,157;
                      ~((d:A->bool) = {})
                      ==> ~((R:(A#A)#A->bool) =
                            (\(x:(A#A)#A).
                                 (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                 (S:(A#A)#A->bool) (x:(A#A)#A))) [171]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),2,55,59,63,85,84,122,125,124,127,170;
                      ~((R:(A#A)#A->bool) =
                        (\(x:(A#A)#A).
                             (R:(A#A)#A->bool) (x:(A#A)#A) \/
                             (S:(A#A)#A->bool) (x:(A#A)#A))) [172]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(d:A->bool = {})") MP_TAC),2,55,59,63,85,84,122,125,124,127,156,171;
                      ((?(s:A->bool).
                            (INFINITE:(A->bool)->bool) (s:A->bool) /\
                            (s:A->bool) SUBSET (k:A->bool) /\
                            (!(x:A#A) (y:A).
                                 (R:(A#A)#A->bool) ((x:A#A),(y:A)) \/
                                 (S:(A#A)#A->bool) ((x:A#A),(y:A))
                                 ==> (x:A#A) IN
                                     (s:A->bool) *_c (s:A->bool) /\
                                     (y:A) IN (s:A->bool)) /\
                            (!(x:A#A).
                                 (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (s:A->bool) /\
                                          ((R:(A#A)#A->bool)
                                           ((x:A#A),(y:A)) \/
                                           (S:(A#A)#A->bool)
                                           ((x:A#A),(y:A))))) /\
                            (!(y:A).
                                 (y:A) IN (s:A->bool)
                                 ==> (?!(x:A#A).
                                          (x:A#A) IN
                                          (s:A->bool) *_c (s:A->bool) /\
                                          ((R:(A#A)#A->bool)
                                           ((x:A#A),(y:A)) \/
                                           (S:(A#A)#A->bool)
                                           ((x:A#A),(y:A)))))) /\
                       (R:(A#A)#A->bool) SUBSET
                       (\(x:(A#A)#A).
                            (R:(A#A)#A->bool) (x:(A#A)#A) \/
                            (S:(A#A)#A->bool) (x:(A#A)#A))) /\
                      ~((R:(A#A)#A->bool) =
                        (\(x:(A#A)#A).
                             (R:(A#A)#A->bool) (x:(A#A)#A) \/
                             (S:(A#A)#A->bool) (x:(A#A)#A))) [173]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),2,55,59,63,85,84,122,125,124,127,152,153,172;
                      ~((?(s:A->bool).
                             (INFINITE:(A->bool)->bool) (s:A->bool) /\
                             (s:A->bool) SUBSET (k:A->bool) /\
                             (!(x:A#A) (y:A).
                                  (\(x':(A#A)#A).
                                       (R:(A#A)#A->bool) (x':(A#A)#A) \/
                                       (S:(A#A)#A->bool) (x':(A#A)#A))
                                  ((x:A#A),(y:A))
                                  ==> (x:A#A) IN
                                      (s:A->bool) *_c (s:A->bool) /\
                                      (y:A) IN (s:A->bool)) /\
                             (!(x:A#A).
                                  (x:A#A) IN
                                  (s:A->bool) *_c (s:A->bool)
                                  ==> (?!(y:A).
                                           (y:A) IN (s:A->bool) /\
                                           (\(x':(A#A)#A).
                                                (R:(A#A)#A->bool)
                                                (x':(A#A)#A) \/
                                                (S:(A#A)#A->bool)
                                                (x':(A#A)#A))
                                           ((x:A#A),(y:A)))) /\
                             (!(y:A).
                                  (y:A) IN (s:A->bool)
                                  ==> (?!(x:A#A).
                                           (x:A#A) IN
                                           (s:A->bool) *_c (s:A->bool) /\
                                           (\(x':(A#A)#A).
                                                (R:(A#A)#A->bool)
                                                (x':(A#A)#A) \/
                                                (S:(A#A)#A->bool)
                                                (x':(A#A)#A))
                                           ((x:A#A),(y:A))))) /\
                        (R:(A#A)#A->bool) SUBSET
                        (\(x:(A#A)#A).
                             (R:(A#A)#A->bool) (x:(A#A)#A) \/
                             (S:(A#A)#A->bool) (x:(A#A)#A))
                        ==> (R:(A#A)#A->bool) =
                            (\(x:(A#A)#A).
                                 (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                 (S:(A#A)#A->bool) (x:(A#A)#A))) [174]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),2,55,59,63,85,84,122,125,124,127,173;
                      ~(?(R':(A#A)#A->bool).
                            (!(x:A#A) (y:A).
                                 (R':(A#A)#A->bool) ((x:A#A),(y:A))
                                 ==> (x:A#A) IN
                                     (k:A->bool) *_c (k:A->bool) /\
                                     (y:A) IN (k:A->bool)) /\
                            (!(x:A#A).
                                 (x:A#A) IN (k:A->bool) *_c (k:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (k:A->bool) /\
                                          (R':(A#A)#A->bool)
                                          ((x:A#A),(y:A)))) /\
                            (!(y:A).
                                 (y:A) IN (k:A->bool)
                                 ==> (?!(x:A#A).
                                          (x:A#A) IN
                                          (k:A->bool) *_c (k:A->bool) /\
                                          (R':(A#A)#A->bool)
                                          ((x:A#A),(y:A)))))
                      ==> ~((?(s:A->bool).
                                 (INFINITE:(A->bool)->bool) (s:A->bool) /\
                                 (s:A->bool) SUBSET (k:A->bool) /\
                                 (!(x:A#A) (y:A).
                                      (\(x':(A#A)#A).
                                           (R:(A#A)#A->bool)
                                           (x':(A#A)#A) \/
                                           (S:(A#A)#A->bool)
                                           (x':(A#A)#A))
                                      ((x:A#A),(y:A))
                                      ==> (x:A#A) IN
                                          (s:A->bool) *_c (s:A->bool) /\
                                          (y:A) IN (s:A->bool)) /\
                                 (!(x:A#A).
                                      (x:A#A) IN
                                      (s:A->bool) *_c (s:A->bool)
                                      ==> (?!(y:A).
                                               (y:A) IN (s:A->bool) /\
                                               (\(x':(A#A)#A).
                                                    (R:(A#A)#A->bool)
                                                    (x':(A#A)#A) \/
                                                    (S:(A#A)#A->bool)
                                                    (x':(A#A)#A))
                                               ((x:A#A),(y:A)))) /\
                                 (!(y:A).
                                      (y:A) IN (s:A->bool)
                                      ==> (?!(x:A#A).
                                               (x:A#A) IN
                                               (s:A->bool) *_c
                                               (s:A->bool) /\
                                               (\(x':(A#A)#A).
                                                    (R:(A#A)#A->bool)
                                                    (x':(A#A)#A) \/
                                                    (S:(A#A)#A->bool)
                                                    (x':(A#A)#A))
                                               ((x:A#A),(y:A))))) /\
                            (R:(A#A)#A->bool) SUBSET
                            (\(x:(A#A)#A).
                                 (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                 (S:(A#A)#A->bool) (x:(A#A)#A))
                            ==> (R:(A#A)#A->bool) =
                                (\(x:(A#A)#A).
                                     (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                     (S:(A#A)#A->bool) (x:(A#A)#A))) [175]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),2,55,59,63,85,84,122,125,124,127,174;
                      ((?(s:A->bool).
                            (INFINITE:(A->bool)->bool) (s:A->bool) /\
                            (s:A->bool) SUBSET (k:A->bool) /\
                            (!(x:A#A) (y:A).
                                 (\(x':(A#A)#A).
                                      (R:(A#A)#A->bool) (x':(A#A)#A) \/
                                      (S:(A#A)#A->bool) (x':(A#A)#A))
                                 ((x:A#A),(y:A))
                                 ==> (x:A#A) IN
                                     (s:A->bool) *_c (s:A->bool) /\
                                     (y:A) IN (s:A->bool)) /\
                            (!(x:A#A).
                                 (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (s:A->bool) /\
                                          (\(x':(A#A)#A).
                                               (R:(A#A)#A->bool)
                                               (x':(A#A)#A) \/
                                               (S:(A#A)#A->bool)
                                               (x':(A#A)#A))
                                          ((x:A#A),(y:A)))) /\
                            (!(y:A).
                                 (y:A) IN (s:A->bool)
                                 ==> (?!(x:A#A).
                                          (x:A#A) IN
                                          (s:A->bool) *_c (s:A->bool) /\
                                          (\(x':(A#A)#A).
                                               (R:(A#A)#A->bool)
                                               (x':(A#A)#A) \/
                                               (S:(A#A)#A->bool)
                                               (x':(A#A)#A))
                                          ((x:A#A),(y:A))))) /\
                       (R:(A#A)#A->bool) SUBSET
                       (\(x:(A#A)#A).
                            (R:(A#A)#A->bool) (x:(A#A)#A) \/
                            (S:(A#A)#A->bool) (x:(A#A)#A))
                       ==> (R:(A#A)#A->bool) =
                           (\(x:(A#A)#A).
                                (R:(A#A)#A->bool) (x:(A#A)#A) \/
                                (S:(A#A)#A->bool) (x:(A#A)#A)))
                      ==> (?(R':(A#A)#A->bool).
                               (!(x:A#A) (y:A).
                                    (R':(A#A)#A->bool) ((x:A#A),(y:A))
                                    ==> (x:A#A) IN
                                        (k:A->bool) *_c (k:A->bool) /\
                                        (y:A) IN (k:A->bool)) /\
                               (!(x:A#A).
                                    (x:A#A) IN
                                    (k:A->bool) *_c (k:A->bool)
                                    ==> (?!(y:A).
                                             (y:A) IN (k:A->bool) /\
                                             (R':(A#A)#A->bool)
                                             ((x:A#A),(y:A)))) /\
                               (!(y:A).
                                    (y:A) IN (k:A->bool)
                                    ==> (?!(x:A#A).
                                             (x:A#A) IN
                                             (k:A->bool) *_c
                                             (k:A->bool) /\
                                             (R':(A#A)#A->bool)
                                             ((x:A#A),(y:A))))) [176]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),2,55,59,63,85,84,122,125,124,127,175;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "\\x:(A#A)#A. R(x) \\/ S(x)")))),2,49,55,59,63,85,84,122,125,124,127,176;
                    (?(R:(A#A)#A->bool).
                         (!(x:A#A) (y:A).
                              (R:(A#A)#A->bool) ((x:A#A),(y:A))
                              ==> ((x:A#A) IN
                                   (s:A->bool) *_c (d:A->bool) \/
                                   (x:A#A) IN
                                   (d:A->bool) *_c (s:A->bool) \/
                                   (x:A#A) IN
                                   (d:A->bool) *_c (d:A->bool)) /\
                                  (y:A) IN (d:A->bool)) /\
                         (!(x:A#A).
                              (x:A#A) IN (s:A->bool) *_c (d:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (s:A->bool) \/
                              (x:A#A) IN (d:A->bool) *_c (d:A->bool)
                              ==> (?!(y:A).
                                       (y:A) IN (d:A->bool) /\
                                       (R:(A#A)#A->bool)
                                       ((x:A#A),(y:A)))) /\
                         (!(y:A).
                              (y:A) IN (d:A->bool)
                              ==> (?!(x:A#A).
                                       ((x:A#A) IN
                                        (s:A->bool) *_c (d:A->bool) \/
                                        (x:A#A) IN
                                        (d:A->bool) *_c (s:A->bool) \/
                                        (x:A#A) IN
                                        (d:A->bool) *_c (d:A->bool)) /\
                                       (R:(A#A)#A->bool)
                                       ((x:A#A),(y:A)))))
                    ==> (?(R:(A#A)#A->bool).
                             (!(x:A#A) (y:A).
                                  (R:(A#A)#A->bool) ((x:A#A),(y:A))
                                  ==> (x:A#A) IN
                                      (k:A->bool) *_c (k:A->bool) /\
                                      (y:A) IN (k:A->bool)) /\
                             (!(x:A#A).
                                  (x:A#A) IN
                                  (k:A->bool) *_c (k:A->bool)
                                  ==> (?!(y:A).
                                           (y:A) IN (k:A->bool) /\
                                           (R:(A#A)#A->bool)
                                           ((x:A#A),(y:A)))) /\
                             (!(y:A).
                                  (y:A) IN (k:A->bool)
                                  ==> (?!(x:A#A).
                                           (x:A#A) IN
                                           (k:A->bool) *_c (k:A->bool) /\
                                           (R:(A#A)#A->bool)
                                           ((x:A#A),(y:A))))) [177]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "S:(A#A)#A->bool"))),2,49,55,59,63,85,84,122,125,124,126;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_C; IN_UNION]),2,49,55,59,63,85,84,122,125,124,177;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)),2,49,55,59,63,85,84,122,121,123;
                (s:A->bool) *_c (d:A->bool) UNION
                (d:A->bool) *_c (s:A->bool) UNION
                (d:A->bool) *_c (d:A->bool) =_c
                (d:A->bool)
                ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [178]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)),2,50,49,55,59,63,85,84,120;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(s:A->bool *_c d) UNION (d *_c s) UNION (d *_c d) =_c d")
  MP_TAC),2,50,49,55,59,63,85,84,119,178;
              (?(u:A->bool).
                   (u:A->bool) SUBSET (k:A->bool) DIFF (s:A->bool) /\
                   (s:A->bool) =_c (u:A->bool))
              ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [179]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:A->bool") STRIP_ASSUME_TAC)),2,50,49,55,59,63,83;
              (s:A->bool) <=_c (k:A->bool) DIFF (s:A->bool)
              ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [180]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_LE_EQ_SUBSET]),2,50,49,55,59,63,179;
              (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [181]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "s:A->bool <=_c k DIFF s")),2,50,49,55,59,63,82,180;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),2,50,49,55,59,63,82,181;
            (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [182] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC
  (ISPECL [parse_term "k DIFF (s:A->bool)"; parse_term "s:A->bool"]
     CARD_LE_TOTAL)),2,50,49,55,59,63,64,81;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),2,50,49,55,59,63,182;
          (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [183]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(s:A->bool) INTER (k DIFF s) = {}") ASSUME_TAC),2,50,49,55,59,61,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),2,50,49,55,59,183;
        (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [184]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s +_c s <=_c (s:A->bool)") ASSUME_TAC),2,50,49,55,57,58;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,50,49,55,184;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(s:A->bool) *_c s =_c s") ASSUME_TAC),2,50,49,53,54;
    (?(a:(A#A)#A->bool).
         (?(s:A->bool).
              (INFINITE:(A->bool)->bool) (s:A->bool) /\
              (s:A->bool) SUBSET (k:A->bool) /\
              (!(x:A#A) (y:A).
                   (a:(A#A)#A->bool) ((x:A#A),(y:A))
                   ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                       (y:A) IN (s:A->bool)) /\
              (!(x:A#A).
                   (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            (a:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
              (!(y:A).
                   (y:A) IN (s:A->bool)
                   ==> (?!(x:A#A).
                            (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                            (a:(A#A)#A->bool) ((x:A#A),(y:A))))) /\
         (!(x:(A#A)#A->bool).
              (?(s:A->bool).
                   (INFINITE:(A->bool)->bool) (s:A->bool) /\
                   (s:A->bool) SUBSET (k:A->bool) /\
                   (!(x':A#A) (y:A).
                        (x:(A#A)#A->bool) ((x':A#A),(y:A))
                        ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                            (y:A) IN (s:A->bool)) /\
                   (!(x':A#A).
                        (x':A#A) IN (s:A->bool) *_c (s:A->bool)
                        ==> (?!(y:A).
                                 (y:A) IN (s:A->bool) /\
                                 (x:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
                   (!(y:A).
                        (y:A) IN (s:A->bool)
                        ==> (?!(x':A#A).
                                 (x':A#A) IN
                                 (s:A->bool) *_c (s:A->bool) /\
                                 (x:(A#A)#A->bool) ((x':A#A),(y:A))))) /\
              (a:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
              ==> (a:(A#A)#A->bool) = (x:(A#A)#A->bool)))
    ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [185]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "R:(A#A)#A->bool")
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "s:A->bool")) ASSUME_TAC))),2,48;
    (?(a:(A#A)#A->bool).
         (\(R:(A#A)#A->bool).
              ?(s:A->bool).
                  (INFINITE:(A->bool)->bool) (s:A->bool) /\
                  (s:A->bool) SUBSET (k:A->bool) /\
                  (!(x:A#A) (y:A).
                       (R:(A#A)#A->bool) ((x:A#A),(y:A))
                       ==> (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                           (y:A) IN (s:A->bool)) /\
                  (!(x:A#A).
                       (x:A#A) IN (s:A->bool) *_c (s:A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                (R:(A#A)#A->bool) ((x:A#A),(y:A)))) /\
                  (!(y:A).
                       (y:A) IN (s:A->bool)
                       ==> (?!(x:A#A).
                                (x:A#A) IN (s:A->bool) *_c (s:A->bool) /\
                                (R:(A#A)#A->bool) ((x:A#A),(y:A)))))
         (a:(A#A)#A->bool) /\
         (!(x:(A#A)#A->bool).
              (\(R:(A#A)#A->bool).
                   ?(s:A->bool).
                       (INFINITE:(A->bool)->bool) (s:A->bool) /\
                       (s:A->bool) SUBSET (k:A->bool) /\
                       (!(x':A#A) (y:A).
                            (R:(A#A)#A->bool) ((x':A#A),(y:A))
                            ==> (x':A#A) IN (s:A->bool) *_c (s:A->bool) /\
                                (y:A) IN (s:A->bool)) /\
                       (!(x':A#A).
                            (x':A#A) IN (s:A->bool) *_c (s:A->bool)
                            ==> (?!(y:A).
                                     (y:A) IN (s:A->bool) /\
                                     (R:(A#A)#A->bool) ((x':A#A),(y:A)))) /\
                       (!(y:A).
                            (y:A) IN (s:A->bool)
                            ==> (?!(x':A#A).
                                     (x':A#A) IN
                                     (s:A->bool) *_c (s:A->bool) /\
                                     (R:(A#A)#A->bool) ((x':A#A),(y:A)))))
              (x:(A#A)#A->bool) /\
              (a:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
              ==> (a:(A#A)#A->bool) = (x:(A#A)#A->bool)))
    ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [186]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),2,185;
    (?(a:(A#A)#A->bool).
         (P:((A#A)#A->bool)->bool) (a:(A#A)#A->bool) /\
         (!(x:(A#A)#A->bool).
              (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool) /\
              (a:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
              ==> (a:(A#A)#A->bool) = (x:(A#A)#A->bool)))
    ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [187]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),2,4,186;
    ((?(x:(A#A)#A->bool). (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)) /\
     (!(c:((A#A)#A->bool)->bool).
          (?(x:(A#A)#A->bool).
               (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)) /\
          (!(x:(A#A)#A->bool).
               (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
               ==> (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool)) /\
          (!(x:(A#A)#A->bool) (y:(A#A)#A->bool).
               (x:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool) /\
               (y:(A#A)#A->bool) IN (c:((A#A)#A->bool)->bool)
               ==> (x:(A#A)#A->bool) SUBSET (y:(A#A)#A->bool) \/
                   (y:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool))
          ==> (P:((A#A)#A->bool)->bool)
              ((UNIONS:(((A#A)#A->bool)->bool)->(A#A)#A->bool)
              (c:((A#A)#A->bool)->bool)))
     ==> (?(a:(A#A)#A->bool).
              (P:((A#A)#A->bool)->bool) (a:(A#A)#A->bool) /\
              (!(x:(A#A)#A->bool).
                   (P:((A#A)#A->bool)->bool) (x:(A#A)#A->bool) /\
                   (a:(A#A)#A->bool) SUBSET (x:(A#A)#A->bool)
                   ==> (a:(A#A)#A->bool) = (x:(A#A)#A->bool))))
    ==> (k:A->bool) *_c (k:A->bool) =_c (k:A->bool) [188]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),2,4,47,187;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "P:((A#A)#A->bool)->bool") ZL_SUBSETS_UNIONS_NONEMPTY)),2,4,188;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC
  (parse_term
     "P = \\R. ?s. INFINITE(s:A->bool) /\\ s SUBSET k /\\\n                 (!x y. R(x,y) ==> x IN (s *_c s) /\\ y IN s) /\\\n                 (!x. x IN (s *_c s) ==> ?!y. y IN s /\\ R(x,y)) /\\\n                 (!y. y IN s ==> ?!x. x IN (s *_c s) /\\ R(x,y))")),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Preservation of finiteness.                                               *)
(* ------------------------------------------------------------------------- *)

let CARD_ADD_FINITE = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> FINITE(s +_c t)`,
  ("@binding:Library/card.ml:1127:4:CARD_ADD_FINITE:0", {miz|!(s:?157753->bool) (t:?157755->bool). (FINITE s /\ FINITE t ==> FINITE (s +_c t)) by SIMP_TAC [add_c; FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
|miz}));;

let CARD_ADD_FINITE_EQ = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE(s +_c t) <=> FINITE s /\ FINITE t`,
  ("@binding:Library/card.ml:1131:4:CARD_ADD_FINITE_EQ:0", {miz|!(s:A->bool) (t:B->bool). (FINITE (s +_c t) <=> FINITE s /\ FINITE t)
proof
  let s be A->bool;
  let t be B->bool;
  FINITE (s +_c t) ==> FINITE s /\ FINITE t [forward]
  proof
    FINITE (s +_c t) ==> FINITE s [first]
    proof
      s <=_c s +_c t [sufficient] by REWRITE_TAC [CARD_LE_ADDL; CARD_LE_ADDR];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE), sufficient;
    FINITE (s +_c t) ==> FINITE t [second]
    proof
      t <=_c s +_c t [sufficient2] by REWRITE_TAC [CARD_LE_ADDL; CARD_LE_ADDR];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE), sufficient2;
  qed by DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th)), first, second;
  FINITE s /\ FINITE t ==> FINITE (s +_c t) [backward] by REWRITE_TAC [CARD_ADD_FINITE];
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_MUL_FINITE = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> FINITE(s *_c t)`,
  ("@binding:Library/card.ml:1138:4:CARD_MUL_FINITE:0", {miz|!(s:?157799->bool) (t:?157801->bool). (FINITE s /\ FINITE t ==> FINITE (s *_c t)) by SIMP_TAC [mul_c; FINITE_PRODUCT];
|miz}));;

let CARD_MUL_FINITE_EQ = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE(s *_c t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  ("@binding:Library/card.ml:1142:4:CARD_MUL_FINITE_EQ:0", {miz|!(s:A->bool) (t:B->bool). (FINITE (s *_c t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t) by REWRITE_TAC [mul_c; GSYM CROSS; FINITE_CROSS_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the "absorption laws" for arithmetic with an infinite cardinal.     *)
(* ------------------------------------------------------------------------- *)

let CARD_MUL_ABSORB_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. INFINITE(t) /\ s <=_c t ==> s *_c t <=_c t`,
  ("@binding:Library/card.ml:1151:4:CARD_MUL_ABSORB_LE:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ s <=_c t ==> s *_c t <=_c t)
proof
  let s be A->bool;
  let t be B->bool;
  assume INFINITE t /\ s <=_c t [hyp];
  s *_c t <=_c t *_c t /\ t *_c t <=_c t [sufficient] by ASM_SIMP_TAC
    [CARD_LE_MUL; CARD_LE_REFL; CARD_SQUARE_INFINITE; CARD_EQ_IMP_LE], hyp;
qed by TRANS_TAC CARD_LE_TRANS `(t:B->bool) *_c t`, hyp, sufficient;
|miz}));;

let CARD_MUL2_ABSORB_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
     INFINITE(u) /\ s <=_c u /\ t <=_c u ==> s *_c t <=_c u`,
  ("@binding:Library/card.ml:1158:4:CARD_MUL2_ABSORB_LE:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (INFINITE u /\ s <=_c u /\ t <=_c u ==> s *_c t <=_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume INFINITE u /\ s <=_c u /\ t <=_c u [hyp];
  s <=_c s /\ t <=_c u [sufficient3] by ASM_REWRITE_TAC [CARD_LE_REFL], hyp;
  s *_c t <=_c s *_c u [sufficient2] by MATCH_MP_TAC CARD_LE_MUL, sufficient3;
  s *_c t <=_c s *_c u /\ s *_c u <=_c u [sufficient] by ASM_SIMP_TAC [CARD_MUL_ABSORB_LE], hyp, sufficient2;
qed by TRANS_TAC CARD_LE_TRANS `(s:A->bool) *_c (u:C->bool)`, hyp, sufficient;
|miz}));;

let CARD_MUL2_ABSORB_LE_ALT = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (INFINITE s \/ INFINITE t) /\ s <=_c u /\ t <=_c u
        ==> s *_c t <=_c u`,
  ("@binding:Library/card.ml:1166:4:CARD_MUL2_ABSORB_LE_ALT:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((INFINITE s \/ INFINITE t) /\ s <=_c u /\ t <=_c u ==> s *_c t <=_c u) by MESON_TAC [CARD_LE_INFINITE; CARD_MUL2_ABSORB_LE];
|miz}));;

let CARD_ADD_ABSORB_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. INFINITE(t) /\ s <=_c t ==> s +_c t <=_c t`,
  ("@binding:Library/card.ml:1172:4:CARD_ADD_ABSORB_LE:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ s <=_c t ==> s +_c t <=_c t)
proof
  let s be A->bool;
  let t be B->bool;
  assume INFINITE t /\ s <=_c t [hyp];
  s +_c t <=_c t *_c t [sufficient2] by (TRANS_TAC CARD_LE_TRANS `(t:B->bool) +_c t` THEN ASM_SIMP_TAC [CARD_ADD_LE_MUL_INFINITE; CARD_LE_ADD; CARD_LE_REFL]), hyp;
  s +_c t <=_c t *_c t /\ t *_c t <=_c t [sufficient] by ASM_SIMP_TAC [CARD_SQUARE_INFINITE; CARD_EQ_IMP_LE], hyp, sufficient2;
qed by TRANS_TAC CARD_LE_TRANS `(t:B->bool) *_c t`, hyp, sufficient;
|miz}));;

let CARD_ADD2_ABSORB_LE = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
     INFINITE(u) /\ s <=_c u /\ t <=_c u ==> s +_c t <=_c u`,
  ("@binding:Library/card.ml:1180:4:CARD_ADD2_ABSORB_LE:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (INFINITE u /\ s <=_c u /\ t <=_c u ==> s +_c t <=_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume INFINITE u /\ s <=_c u /\ t <=_c u [hyp];
  s <=_c s /\ t <=_c u [sufficient3] by ASM_REWRITE_TAC [CARD_LE_REFL], hyp;
  s +_c t <=_c s +_c u [sufficient2] by MATCH_MP_TAC CARD_LE_ADD, sufficient3;
  s +_c t <=_c s +_c u /\ s +_c u <=_c u [sufficient] by ASM_SIMP_TAC [CARD_ADD_ABSORB_LE], hyp, sufficient2;
qed by TRANS_TAC CARD_LE_TRANS `(s:A->bool) +_c (u:C->bool)`, hyp, sufficient;
|miz}));;

let CARD_MUL_ABSORB = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
     INFINITE(t) /\ ~(s = {}) /\ s <=_c t ==> s *_c t =_c t`,
  ("@binding:Library/card.ml:1188:4:CARD_MUL_ABSORB:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ ~(s = {}) /\ s <=_c t ==> s *_c t =_c t)
proof
  (!(s :A->bool).
   (!(t :B->bool).
    INFINITE t /\ ~(s = {}) /\ s <=_c t ==> t <=_c s *_c t)) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    assume INFINITE t /\ ~(s = {}) /\ s <=_c t [hyp];
    INFINITE t [part] by MESON_TAC, hyp;
    ~(s = {}) [part2] by MESON_TAC, hyp;
    s <=_c t [part3] by MESON_TAC, hyp;
    now [sufficient2]
      let a be A;
      assume a IN s [hyp2];
      thus t <=_c s *_c t
      proof
        exists f.
            (forall x. x IN t ==> f x IN s *_c t) /\
            (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y) [sufficient3]
        proof
          take (\(x :B). a,x);
        qed by ASM_SIMP_TAC [IN_CARD_MUL; PAIR_EQ], hyp2;
      qed by REWRITE_TAC [le_c], sufficient3;
    end;
  qed by FIRST_X_ASSUM
    ((o) (X_CHOOSE_TAC `a:A`)
       (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, part3, sufficient2;
qed by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_MUL_ABSORB_LE], sufficient;
|miz}));;

let CARD_ADD_ABSORB_LEFT = Miz3_inline.prove
 (`!s:A->bool t:B->bool. INFINITE(t) /\ s <=_c t ==> s +_c t =_c t`,
  ("@binding:Library/card.ml:1197:4:CARD_ADD_ABSORB_LEFT:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ s <=_c t ==> s +_c t =_c t) by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_ADDL; CARD_ADD_ABSORB_LE];
|miz}));;

let CARD_ADD_ABSORB_RIGHT = Miz3_inline.prove
 (`!s:A->bool t:B->bool. INFINITE(s) /\ t <=_c s ==> s +_c t =_c s`,
  ("@binding:Library/card.ml:1201:4:CARD_ADD_ABSORB_RIGHT:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE s /\ t <=_c s ==> s +_c t =_c s)
proof
  let s be A->bool;
  let t be B->bool;
  assume INFINITE s /\ t <=_c s [hyp];
qed by (TRANS_TAC CARD_EQ_TRANS `(t:B->bool) +_c (s:A->bool)` THEN ASM_SIMP_TAC [CARD_ADD_ABSORB_LEFT; CARD_ADD_SYM]), hyp;
|miz}));;

let CARD_UNION_ABSORB_LEFT = Miz3_inline.prove
 (`!s t:A->bool. INFINITE(t) /\ s <=_c t ==> s UNION t =_c t`,
  ("@binding:Library/card.ml:1207:4:CARD_UNION_ABSORB_LEFT:0", {miz|!(s:A->bool) t. (INFINITE t /\ s <=_c t ==> s UNION t =_c t)
proof
  let s t be A->bool;
  assume INFINITE t /\ s <=_c t [hyp];
  s +_c t =_c t [sufficient5] by ASM_SIMP_TAC [CARD_ADD_ABSORB_LEFT], hyp;
  s +_c t <=_c t [sufficient4] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient5;
  s UNION t <=_c s +_c t /\ s +_c t <=_c t [sufficient3] by REWRITE_TAC [UNION_LE_ADD_C], sufficient4;
  s UNION t <=_c t [sufficient2] by TRANS_TAC CARD_LE_TRANS `(s:A->bool) +_c (t:A->bool)`, hyp, sufficient3;
  s UNION t <=_c t /\ t <=_c s UNION t [sufficient] by SIMP_TAC [CARD_LE_SUBSET; SUBSET_UNION], hyp, sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_UNION_ABSORB_RIGHT = Miz3_inline.prove
 (`!s t:A->bool. INFINITE(s) /\ t <=_c s ==> s UNION t =_c s`,
  ("@binding:Library/card.ml:1215:4:CARD_UNION_ABSORB_RIGHT:0", {miz|!(s:A->bool) t. (INFINITE s /\ t <=_c s ==> s UNION t =_c s) by (ONCE_REWRITE_TAC [UNION_COMM] THEN REWRITE_TAC [CARD_UNION_ABSORB_LEFT]);
|miz}));;

let CARD_ADD2_ABSORB_LT = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        INFINITE u /\ s <_c u /\ t <_c u ==> s +_c t <_c u`,
  ("@binding:Library/card.ml:1219:4:CARD_ADD2_ABSORB_LT:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  (!(u :C->bool). INFINITE u /\ s <_c u /\ t <_c u ==> s +_c t <_c u))) [1]
proof
  (!(s :A->bool).
   (!(t :B->bool).
    (!(u :C->bool).
     t <_c u ==> s <_c u ==> INFINITE u ==> s +_c t <_c u))) [2]
  proof
    let s be A->bool;
    let t be B->bool;
    let u be C->bool;
    assume t <_c u [3];
    assume s <_c u [4];
    assume INFINITE u [5];
    FINITE (s +_c t) ==> s +_c t <_c u [6]
    proof
      assume FINITE (s +_c t) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [CARD_LT_FINITE_INFINITE]),5,4,3,7;
    ~FINITE (s +_c t) ==> s +_c t <_c u [8]
    proof
      assume ~FINITE (s +_c t) [9];
      s <=_c t ==> s +_c t <_c u [10]
      proof
        assume s <=_c t [11];
        FINITE t ==> s +_c t <_c u [12]
        proof
          assume FINITE t [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_LE_FINITE; CARD_ADD_FINITE]),5,4,3,9,11,13;
        ~FINITE t ==> s +_c t <_c u [14]
        proof
          assume ~FINITE t [15];
          INFINITE t /\ s <=_c t /\ t <=_c t [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INFINITE; CARD_LE_REFL]),5,4,3,9,11,15;
          s +_c t <=_c t [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD2_ABSORB_LE),5,4,3,9,11,15,16;
          s +_c t <=_c t /\ t <_c u [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,11,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "t:B->bool")),5,4,3,9,11,15,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE(t:B->bool)")),5,4,3,9,11,12,14;
      t <=_c s ==> s +_c t <_c u [19]
      proof
        assume t <=_c s [20];
        FINITE s ==> s +_c t <_c u [21]
        proof
          assume FINITE s [22];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_LE_FINITE; CARD_ADD_FINITE]),5,4,3,9,20,22;
        ~FINITE s ==> s +_c t <_c u [23]
        proof
          assume ~FINITE s [24];
          INFINITE s /\ s <=_c s /\ t <=_c s [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INFINITE; CARD_LE_REFL]),5,4,3,9,20,24;
          s +_c t <=_c s [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD2_ABSORB_LE),5,4,3,9,20,24,25;
          s +_c t <=_c s /\ s <_c u [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,20,24,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "s:A->bool")),5,4,3,9,20,24,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),5,4,3,9,20,21,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC
  (ISPECL [parse_term "s:A->bool"; parse_term "t:B->bool"] CARD_LE_TOTAL)),5,4,3,9,10,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE((s:A->bool) +_c (t:B->bool))")),5,4,3,6,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_DIFF_ABSORB = Miz3_inline.prove
 (`!s t:A->bool. INFINITE s /\ t <_c s ==> s DIFF t =_c s`,
  ("@binding:Library/card.ml:1236:4:CARD_DIFF_ABSORB:0", {miz|!(s:A->bool) t. (INFINITE s /\ t <_c s ==> s DIFF t =_c s)
proof
  now [sufficient3]
    let t s be A->bool;
    assume INFINITE s [hyp];
    assume t <_c s [hyp2];
    assume s DIFF t <_c s [hyp3];
    thus false
    proof
      s DIFF t UNION t <_c s [sufficient6] by (TRANS_TAC CARD_LET_TRANS `(s DIFF t:A->bool) +_c t` THEN ASM_SIMP_TAC [UNION_LE_ADD_C; CARD_ADD2_ABSORB_LT]), hyp, hyp2, hyp3;
      s <=_c s DIFF t UNION t ==> false [sufficient5] by REWRITE_TAC [CARD_NOT_LE], sufficient6;
      s SUBSET s DIFF t UNION t ==> false [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET)), hyp, hyp2, hyp3, sufficient5;
    qed by MP_TAC (SET_RULE `s SUBSET (s DIFF t) UNION t:A->bool`), hyp, hyp2, hyp3, sufficient4;
  end;
  (!(s :A->bool). forall t. INFINITE s /\ t <_c s ==> ~(s DIFF t <_c s)) [sufficient2] by REPEAT STRIP_TAC, sufficient3;
  (!(s :A->bool). forall t. INFINITE s /\ t <_c s ==> s <=_c s DIFF t) [sufficient] by REWRITE_TAC [GSYM CARD_NOT_LT], sufficient2;
qed by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_SUBSET; SUBSET_DIFF], sufficient;
|miz}));;

let CARD_LT_ADD = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
        s <_c s' /\ t <_c t' ==> s +_c t <_c s' +_c t'`,
  ("@binding:Library/card.ml:1246:4:CARD_LT_ADD:0", {miz|(!(s :A->bool).
 (!(s' :B->bool).
  (!(t :C->bool).
   (!(t' :D->bool). s <_c s' /\ t <_c t' ==> s +_c t <_c s' +_c t')))) [1]
proof
  (!(s :A->bool).
   (!(t :C->bool).
    (!(s' :B->bool).
     (!(t' :D->bool). t <_c t' ==> s <_c s' ==> s +_c t <_c s' +_c t')))) [2]
  proof
    let s be A->bool;
    let t be C->bool;
    let s' be B->bool;
    let t' be D->bool;
    assume t <_c t' [3];
    assume s <_c s' [4];
    FINITE (s' +_c t') ==> s +_c t <_c s' +_c t' [5]
    proof
      assume FINITE (s' +_c t') [6];
      FINITE t' ==> FINITE s' ==> s +_c t <_c s' +_c t' [7]
      proof
        assume FINITE t' [8];
        assume FINITE s' [9];
        FINITE s [10] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o)
     ((o) MATCH_MP_TAC
        (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE)))
     (MATCH_MP CARD_LT_IMP_LE))),4,3,9,8,9;
        FINITE t [11] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o)
     ((o) MATCH_MP_TAC
        (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE)))
     (MATCH_MP CARD_LT_IMP_LE))),4,3,9,8,8;
        FINITE s /\ FINITE t [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,8,10,11;
        FINITE t ==> FINITE s ==> s +_c t <_c s' +_c t' [13]
        proof
          assume FINITE t [14];
          assume FINITE s [15];
          CARD t < CARD t'
          ==> CARD s < CARD s'
          ==> CARD s + CARD t < CARD s' + CARD t' [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),9,8,15,14;
          t <_c t' ==> s <_c s' ==> s +_c t <_c s' +_c t' [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LT_CARD; CARD_ADD_FINITE; CARD_ADD_C]),9,8,15,14,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(s:A->bool) <_c (s':B->bool)";
  parse_term "(t:C->bool) <_c (t':D->bool)"]),4,3,9,8,15,14,17;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(s:A->bool) /\\ FINITE(t:C->bool)")
  STRIP_ASSUME_TAC),4,3,9,8,12,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [CARD_ADD_FINITE_EQ]))),4,3,6,7;
    ~FINITE (s' +_c t') ==> s +_c t <_c s' +_c t' [18]
    proof
      assume ~FINITE (s' +_c t') [19];
      s <_c s' /\ s' <=_c s' +_c t' [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [CARD_LE_ADDR]),4,3,19;
      s <_c s' +_c t' [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "s':B->bool")),4,3,19,20;
      t <_c t' /\ t' <=_c s' +_c t' [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [CARD_LE_ADDL]),4,3,19;
      t <_c s' +_c t' [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "t':D->bool")),4,3,19,22;
      s <_c s' +_c t' /\ t <_c s' +_c t' [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,19,21,23;
      INFINITE (s' +_c t') /\ s <_c s' +_c t' /\ t <_c s' +_c t' [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INFINITE]),4,3,19,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD2_ABSORB_LT),4,3,19,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE((s':B->bool) +_c (t':D->bool))")),4,3,5,18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_LE_ADD_LCANCEL = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE s \/ s <=_c u) /\
        s +_c t <=_c s +_c u
        ==> t <=_c u`,
  ("@binding:Library/card.ml:1271:4:CARD_LE_ADD_LCANCEL:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  (!(u :C->bool).
   (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u ==> t <=_c u))) [1]
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  FINITE u
  ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u
  ==> t <=_c u [2]
  proof
    assume FINITE u [3];
    FINITE s ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u ==> t <=_c u [4]
    proof
      assume FINITE s [5];
      FINITE t
      ==> CARD s + CARD t <= CARD s + CARD u
      ==> CARD t <= CARD u [6]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [LE_ADD_LCANCEL]),3,5;
      (FINITE (s +_c u) ==> FINITE (s +_c t))
      ==> s +_c t <=_c s +_c u
      ==> t <=_c u [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CARD_LE_CARD; CARD_ADD_FINITE_EQ; CARD_ADD_C]),3,5,6;
      s +_c t <=_c s +_c u ==> t <=_c u [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE) th)))),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),3,5,8;
    ~FINITE s ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u ==> t <=_c u [9]
    proof
      assume ~FINITE s [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CARD_LE_FINITE]),3,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),3,4,9;
  ~FINITE u
  ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u
  ==> t <=_c u [11]
  proof
    assume ~FINITE u [12];
    FINITE t ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u ==> t <=_c u [13]
    proof
      assume FINITE t [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CARD_LE_FINITE_INFINITE; INFINITE]),12,14;
    ~FINITE t ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u ==> t <=_c u [15]
    proof
      assume ~FINITE t [16];
      s <=_c u
      ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u
      ==> t <=_c u [17]
      proof
        assume s <=_c u [18];
        s <=_c t ==> s +_c t <=_c s +_c u ==> t <=_c u [19]
        proof
          assume s <=_c t [20];
          INFINITE t /\ s <=_c t [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INFINITE]),12,16,18,20;
          s +_c t =_c t [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD_ABSORB_LEFT),12,16,18,20,21;
          INFINITE u /\ s <=_c u [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INFINITE]),12,16,18,20;
          s +_c u =_c u [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD_ABSORB_LEFT),12,16,18,20,23;
          s +_c t =_c t /\ s +_c u =_c u [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),12,16,18,20,22,24;
          (s +_c t <=_c s +_c u) = (t <=_c u) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_CONG),12,16,18,20,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),12,16,18,20,26;
        ~(s <=_c t) ==> s +_c t <=_c s +_c u ==> t <=_c u [27]
        proof
          assume ~(s <=_c t) [28];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [CARD_NOT_LE; CARD_LT_IMP_LE; CARD_LE_TRANS]),12,16,18,28;
        s +_c t <=_c s +_c u ==> t <=_c u [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) <=_c (t:B->bool)")),12,16,18,19,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),12,16,18,29;
      ~(s <=_c u)
      ==> (FINITE s \/ s <=_c u) /\ s +_c t <=_c s +_c u
      ==> t <=_c u [30]
      proof
        assume ~(s <=_c u) [31];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CARD_LE_FINITE_INFINITE; INFINITE]),12,16,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) <=_c (u:C->bool)")),12,16,17,30;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "FINITE(t:B->bool)")),12,13,15;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "FINITE(u:C->bool)")),2,11;
|miz}));;

let CARD_LE_ADD_LCANCEL_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE s \/ s <=_c u)
        ==> (s +_c t <=_c s +_c u <=> t <=_c u)`,
  ("@binding:Library/card.ml:1296:4:CARD_LE_ADD_LCANCEL_EQ:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (FINITE s \/ s <=_c u ==> (s +_c t <=_c s +_c u <=> t <=_c u))
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume FINITE s \/ s <=_c u [hyp];
  s +_c t <=_c s +_c u ==> t <=_c u [forward] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_LCANCEL), hyp;
  t <=_c u ==> s +_c t <=_c s +_c u [backward] by ASM_SIMP_TAC [CARD_LE_ADD; CARD_LE_REFL];
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_LE_ADD_RCANCEL = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE u \/ u <=_c t) /\
        s +_c u <=_c t +_c u
        ==> s <=_c t`,
  ("@binding:Library/card.ml:1305:4:CARD_LE_ADD_RCANCEL:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((FINITE u \/ u <=_c t) /\ s +_c u <=_c t +_c u ==> s <=_c t)
proof
  (!(s :A->bool).
   (!(t :B->bool).
    (!(u :C->bool).
     (FINITE u \/ u <=_c t) /\ u +_c s <=_c u +_c t ==> s <=_c t))) [sufficient] by REWRITE_TAC [CARD_LE_ADD_LCANCEL];
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"s +_c u <=_c t +_c u <=> u +_c s <=_c u +_c t\"),\n      (then_ (MATCH_MP_TAC CARD_LE_CONG) (REWRITE_TAC [CARD_ADD_SYM]))) in\nONCE_REWRITE_TAC [lemma]", sufficient;
|miz}));;

let CARD_LE_ADD_RCANCEL_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE u \/ u <=_c t)
        ==> (s +_c u <=_c t +_c u <=> s <=_c t)`,
  ("@binding:Library/card.ml:1315:4:CARD_LE_ADD_RCANCEL_EQ:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (FINITE u \/ u <=_c t ==> (s +_c u <=_c t +_c u <=> s <=_c t))
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume FINITE u \/ u <=_c t [hyp];
  s +_c u <=_c t +_c u ==> s <=_c t [forward] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_RCANCEL), hyp;
  s <=_c t ==> s +_c u <=_c t +_c u [backward] by ASM_SIMP_TAC [CARD_LE_ADD; CARD_LE_REFL];
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE s \/ s <=_c t /\ s <=_c u) /\
        s +_c t =_c s +_c u
        ==> t =_c u`,
  ("@binding:Library/card.ml:1324:4:CARD_EQ_ADD_LCANCEL:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((FINITE s \/ s <=_c t /\ s <=_c u) /\ s +_c t =_c s +_c u ==> t =_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [sufficient]
    assume FINITE s \/ s <=_c t /\ s <=_c u [hyp];
    thus s +_c t =_c s +_c u ==> t =_c u
    proof
      (s +_c t <=_c s +_c u ==> t <=_c u) /\
      (s +_c u <=_c s +_c t ==> u <=_c t) [sufficient3]
      proof
        thus s +_c t <=_c s +_c u ==> t <=_c u
        proof
          FINITE s \/ s <=_c u [sufficient5] by ASM_MESON_TAC [], hyp;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_LCANCEL), sufficient5;
        thus s +_c u <=_c s +_c t ==> u <=_c t
        proof
          FINITE s \/ s <=_c t [sufficient4] by ASM_MESON_TAC [], hyp;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_LCANCEL), sufficient4;
      end;
      s +_c t <=_c s +_c u /\ s +_c u <=_c s +_c t ==> t <=_c u /\ u <=_c t [sufficient2] by MATCH_MP_TAC MONO_AND, sufficient3;
    qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let CARD_EQ_ADD_LCANCEL_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE s \/ s <=_c t /\ s <=_c u)
        ==> (s +_c t =_c s +_c u <=> t =_c u)`,
  ("@binding:Library/card.ml:1334:4:CARD_EQ_ADD_LCANCEL_EQ:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (FINITE s \/ s <=_c t /\ s <=_c u ==> (s +_c t =_c s +_c u <=> t =_c u))
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume FINITE s \/ s <=_c t /\ s <=_c u [hyp];
  s +_c t <=_c s +_c u <=> t <=_c u [first]
  proof
    FINITE s \/ s <=_c u [sufficient2] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC CARD_LE_ADD_LCANCEL_EQ, sufficient2;
  s +_c u <=_c s +_c t <=> u <=_c t [second]
  proof
    FINITE s \/ s <=_c t [sufficient3] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC CARD_LE_ADD_LCANCEL_EQ, sufficient3;
  s +_c t <=_c s +_c u /\ s +_c u <=_c s +_c t <=> t <=_c u /\ u <=_c t [sufficient] by BINOP_TAC, hyp, first, second;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE u \/ u <=_c s /\ u <=_c t) /\
        s +_c u =_c t +_c u
        ==> s =_c t`,
  ("@binding:Library/card.ml:1342:4:CARD_EQ_ADD_RCANCEL:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((FINITE u \/ u <=_c s /\ u <=_c t) /\ s +_c u =_c t +_c u ==> s =_c t)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  now [sufficient]
    assume FINITE u \/ u <=_c s /\ u <=_c t [hyp];
    thus s +_c u =_c t +_c u ==> s =_c t
    proof
      (s +_c u <=_c t +_c u ==> s <=_c t) /\
      (t +_c u <=_c s +_c u ==> t <=_c s) [sufficient3]
      proof
        thus s +_c u <=_c t +_c u ==> s <=_c t
        proof
          FINITE u \/ u <=_c t [sufficient5] by ASM_MESON_TAC [], hyp;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_RCANCEL), sufficient5;
        thus t +_c u <=_c s +_c u ==> t <=_c s
        proof
          FINITE u \/ u <=_c s [sufficient4] by ASM_MESON_TAC [], hyp;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_ADD_RCANCEL), sufficient4;
      end;
      s +_c u <=_c t +_c u /\ t +_c u <=_c s +_c u ==> s <=_c t /\ t <=_c s [sufficient2] by MATCH_MP_TAC MONO_AND, sufficient3;
    qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let CARD_EQ_ADD_RCANCEL_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool).
        (FINITE u \/ u <=_c s /\ u <=_c t)
        ==> (s +_c u =_c t +_c u <=> s =_c t)`,
  ("@binding:Library/card.ml:1352:4:CARD_EQ_ADD_RCANCEL_EQ:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). (FINITE u \/ u <=_c s /\ u <=_c t ==> (s +_c u =_c t +_c u <=> s =_c t))
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  assume FINITE u \/ u <=_c s /\ u <=_c t [hyp];
  s +_c u <=_c t +_c u <=> s <=_c t [first]
  proof
    FINITE u \/ u <=_c t [sufficient2] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC CARD_LE_ADD_RCANCEL_EQ, sufficient2;
  t +_c u <=_c s +_c u <=> t <=_c s [second]
  proof
    FINITE u \/ u <=_c s [sufficient3] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC CARD_LE_ADD_RCANCEL_EQ, sufficient3;
  s +_c u <=_c t +_c u /\ t +_c u <=_c s +_c u <=> s <=_c t /\ t <=_c s [sufficient] by BINOP_TAC, hyp, first, second;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_LE_UNIONS2 = Miz3_inline.prove
 (`!u:((A->bool)->bool) k:B->bool l:C->bool.
     u <=_c k /\ (!s. s IN u ==> s <=_c l) ==> UNIONS u <=_c k *_c l`,
  ("@binding:Library/card.ml:1360:4:CARD_LE_UNIONS2:0", {miz|(!(u :(A->bool)->bool).
 (!(k :B->bool).
  (!(l :C->bool).
   u <=_c k /\ (!s. s IN u ==> s <=_c l) ==> UNIONS u <=_c k *_c l))) [1]
proof
  let u be (A->bool)->bool;
  let k be B->bool;
  let l be C->bool;
  !f g.
      u SUBSET IMAGE f k /\ (!s. s IN u ==> s SUBSET IMAGE (g s) l)
      ==> UNIONS u <=_c k *_c l [2]
  proof
    let f be B->A->bool;
    let g be (A->bool)->C->A;
    (!s. s IN u ==> s SUBSET IMAGE (g s) l)
    ==> u SUBSET IMAGE f k
    ==> UNIONS u <=_c k *_c l [3]
    proof
      assume !s. s IN u ==> s SUBSET IMAGE (g s) l [4];
      assume u SUBSET IMAGE f k [5];
      (!x. x IN u ==> (?x'. x = f x' /\ x' IN k))
      ==> (!s.
               s IN u ==> (!x. x IN s ==> (?x'. x = g s x' /\ x' IN l)))
      ==> (!x.
               (?t. t IN u /\ x IN t)
               ==> (?p1 p2. x = g (f p1) p2 /\ p1 IN k /\ p2 IN l)) [6]
        from MESON_TAC [];
      u SUBSET IMAGE f k
      ==> (!s. s IN u ==> s SUBSET IMAGE (g s) l)
      ==> UNIONS u SUBSET IMAGE (\(x,y). g (f x) y) (k *_c l) [7]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SUBSET; IN_UNIONS; IN_IMAGE; mul_c; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM]),6;
      UNIONS u SUBSET IMAGE (\(x,y). g (f x) y) (k *_c l) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,7;
      UNIONS u <=_c IMAGE (\(x,y). g (f x) y) (k *_c l) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),5,4,8;
      UNIONS u <=_c IMAGE (\(x,y). g (f x) y) (k *_c l) /\
      IMAGE (\(x,y). g (f x) y) (k *_c l) <=_c k *_c l [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_LE_IMAGE]),5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term
     "IMAGE (\\(x,y). (g:(A->bool)->C->A) (f x) y)\n          ((k:B->bool) *_c (l:C->bool))")),5,4,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !f f'.
      u SUBSET IMAGE f k /\ (!s. s IN u ==> s SUBSET IMAGE (f' s) l)
      ==> UNIONS u <=_c k *_c l [11] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:B->A->bool"; parse_term "g:(A->bool)->C->A"]),2;
  (?f.
       u SUBSET IMAGE f k /\
       (?f. !s. s IN u ==> s SUBSET IMAGE (f s) l))
  ==> UNIONS u <=_c k *_c l [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),11;
  (?f. u SUBSET IMAGE f k) /\ (!s. s IN u ==> (?f. s SUBSET IMAGE f l))
  ==> UNIONS u <=_c k *_c l [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_AND_EXISTS_THM]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LE_C_IMAGE_SUBSET]),13;
|miz}));;

let CARD_LE_UNIONS = Miz3_inline.prove
 (`!k:B->bool u:(A->bool)->bool.
        INFINITE k /\ u <=_c k /\ (!s. s IN u ==> s <=_c k)
        ==> UNIONS u <=_c k`,
  ("@binding:Library/card.ml:1377:4:CARD_LE_UNIONS:0", {miz|!(k:B->bool) (u:(A->bool)->bool). (INFINITE k /\ u <=_c k /\ (forall s. s IN u ==> s <=_c k)
==> UNIONS u <=_c k)
proof
  let k be B->bool;
  let u be (A->bool)->bool;
  now [sufficient]
    assume INFINITE k [hyp];
    thus UNIONS u <=_c k *_c k ==> UNIONS u <=_c k
    proof
      k *_c k =_c k [sufficient3] by MATCH_MP_TAC CARD_SQUARE_INFINITE, hyp;
      k *_c k <=_c k [sufficient2] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient3;
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient2;
  end;
qed by DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (MATCH_MP CARD_LE_UNIONS2))), sufficient;
|miz}));;

let CARD_LE_DISJOINT_UNIONS = Miz3_inline.prove
 (`!(s:(A->bool)->bool) (t:B->bool).
        pairwise DISJOINT s /\ (!u. u IN s ==> t <=_c u)
        ==> s *_c t <=_c UNIONS s`,
  ("@binding:Library/card.ml:1387:4:CARD_LE_DISJOINT_UNIONS:0", {miz|!(s:(A->bool)->bool) (t:B->bool). (pairwise DISJOINT s /\ (forall u. u IN s ==> t <=_c u)
==> s *_c t <=_c UNIONS s)
proof
  let s be (A->bool)->bool;
  let t be B->bool;
  now [sufficient2]
    assume forall x y.
        x IN s /\ y IN s /\ ~(x = y) ==> (forall x'. ~(x' IN x /\ x' IN y)) [hyp];
    thus (forall u. u IN s ==> t <=_c u) ==> s *_c t <=_c UNIONS s
    proof
      forall f.
          (forall u.
               u IN s
               ==> (forall x. x IN t ==> f u x IN u) /\
                   (forall x y. x IN t /\ y IN t /\ f u x = f u y ==> x = y))
          ==> (exists f.
                   (forall x. x IN s *_c t ==> f x IN UNIONS s) /\
                   (forall x y.
                        x IN s *_c t /\ y IN s *_c t /\ f x = f y ==> x = y)) [sufficient5]
      proof
        let f be (A->bool)->B->A;
        assume forall u.
            u IN s
            ==> (forall x. x IN t ==> f u x IN u) /\
                (forall x y. x IN t /\ y IN t /\ f u x = f u y ==> x = y) [hyp2];
        (forall x. x IN s *_c t ==> (\(u,y). f u y) x IN UNIONS s) /\
        (forall x y.
             x IN s *_c t /\
             y IN s *_c t /\
             (\(u,y). f u y) x = (\(u,y). f u y) y
             ==> x = y) [sufficient6] by (REWRITE_TAC [FORALL_PAIR_THM; IN_CARD_MUL; IN_UNIONS; PAIR_EQ] THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by EXISTS_TAC `\(u,y). (f:(A->bool)->B->A) u y`, hyp, hyp2, sufficient6;
      (forall u.
           exists f.
               u IN s
               ==> (forall x. x IN t ==> f x IN u) /\
                   (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
      ==> (exists f.
               (forall x. x IN s *_c t ==> f x IN UNIONS s) /\
               (forall x y.
                    x IN s *_c t /\ y IN s *_c t /\ f x = f y ==> x = y)) [sufficient4] by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient5;
      (forall u.
           u IN s
           ==> (exists f.
                    (forall x. x IN t ==> f x IN u) /\
                    (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y)))
      ==> (exists f.
               (forall x. x IN s *_c t ==> f x IN UNIONS s) /\
               (forall x y.
                    x IN s *_c t /\ y IN s *_c t /\ f x = f y ==> x = y)) [sufficient3] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM], hyp, sufficient4;
    qed by REWRITE_TAC [le_c], sufficient3;
  end;
  (forall x y.
       x IN s /\ y IN s /\ ~(x = y)
       ==> (forall x'. ~(x' IN x /\ x' IN y))) /\
  (forall u. u IN s ==> t <=_c u)
  ==> s *_c t <=_c UNIONS s [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC
  [pairwise;
  SET_RULE `DISJOINT s t <=> !x. ~(x IN s /\ x IN t)`], sufficient;
|miz}));;

let CARD_EQ_DISJOINT_UNIONS = Miz3_inline.prove
 (`!(s:(A->bool)->bool) (t:B->bool).
        pairwise DISJOINT s /\ (!u. u IN s ==> u =_c t)
        ==> UNIONS s =_c s *_c t`,
  ("@binding:Library/card.ml:1401:4:CARD_EQ_DISJOINT_UNIONS:0", {miz|!(s:(A->bool)->bool) (t:B->bool). (pairwise DISJOINT s /\ (forall u. u IN s ==> u =_c t)
==> UNIONS s =_c s *_c t)
proof
  now [first]
    let s be (A->bool)->bool;
    let t be B->bool;
    assume forall u. u IN s ==> u <=_c t /\ t <=_c u [hyp2];
    thus UNIONS s <=_c s *_c t
    proof
      s <=_c s /\ (forall s'. s' IN s ==> s' <=_c t) [sufficient2] by ASM_SIMP_TAC [CARD_LE_REFL], hyp2;
    qed by MATCH_MP_TAC CARD_LE_UNIONS2, sufficient2;
  end;
  now [second]
    let t be B->bool;
    let s be (A->bool)->bool;
    assume pairwise DISJOINT s [hyp3];
    assume forall u. u IN s ==> u <=_c t /\ t <=_c u [hyp4];
    thus s *_c t <=_c UNIONS s by ASM_SIMP_TAC [CARD_LE_DISJOINT_UNIONS], hyp3, hyp4;
  end;
  (!(s :(A->bool)->bool).
   (!(t :B->bool).
    pairwise DISJOINT s /\ (forall u. u IN s ==> u <=_c t /\ t <=_c u)
    ==> UNIONS s <=_c s *_c t /\ s *_c t <=_c UNIONS s)) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_IMAGE_MUL_FIBRES = Miz3_inline.prove
 (`!(f:A->B) s (t:C->bool).
           (!x. x IN s ==> {z | z IN s /\ f z = f x} =_c t)
           ==> IMAGE f s *_c t =_c s`,
  ("@binding:Library/card.ml:1409:4:CARD_EQ_IMAGE_MUL_FIBRES:0", {miz|(!(f :A->B).
 !s (t :C->bool).
     (!x. x IN s ==> {z | z IN s /\ f z = f x} =_c (t :C->bool))
     ==> IMAGE f s *_c (t :C->bool) =_c s) [1]
proof
  (!(f :A->B).
   (!(t :C->bool).
    !s.
        (!x. x IN s ==> {z | z IN s /\ f z = f x} =_c t)
        ==> IMAGE f s *_c t =_c s)) [2]
  proof
    let f be A->B;
    let t be C->bool;
    let s be A->bool;
    !k.
    (!x.
    x IN s
    ==> (!x'. x' IN t ==> k x x' IN s /\ f (k x x') = f x) /\
       (!y. y IN s /\ f y = f x ==> (?!x'. x' IN t /\ k x x' = y)))
    ==> (?f'.
       (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
       (!y. y IN s ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [3]
    proof
      let k be A->C->A;
      (!x.
           x IN s
           ==> (!x'. x' IN t ==> k x x' IN s /\ f (k x x') = f x) /\
               (!y.
                    y IN s /\ f y = f x
                    ==> (?!x'. x' IN t /\ k x x' = y)))
      ==> (?f'.
               (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
               (!y. y IN s ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [4]
      proof
        assume !x.
                   x IN s
                   ==> (!x'.
                            x' IN t ==> k x x' IN s /\ f (k x x') = f x) /\
                       (!y.
                            y IN s /\ f y = f x
                            ==> (?!x'. x' IN t /\ k x x' = y)) [5];
        !y. y IN IMAGE f s ==> (?x. x IN s /\ f x = y) [6]
          by MIZ3_HOL_CONTEXT [""] (SET_TAC []),5;
        !h.
            (!y. y IN IMAGE f s ==> h y IN s /\ f (h y) = y)
            ==> (?f'.
                     (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
                     (!y.
                          y IN s
                          ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [7]
        proof
          let h be B->A;
          assume !y. y IN IMAGE f s ==> h y IN s /\ f (h y) = y [8];
          (!x. x IN s ==> h (f x) IN s /\ f (h (f x)) = f x)
          ==> (!x. x IN s ==> (!p2. p2 IN t ==> k (h (f x)) p2 IN s)) /\
              (!y.
                   y IN s
                   ==> (?x.
                            x IN s /\
                            (?p2. p2 IN t /\ k (h (f x)) p2 = y)) /\
                       (!x.
                            x IN s
                            ==> (!p2.
                                     p2 IN t
                                     ==> k (h (f x)) p2 = y
                                     ==> (!x'.
                                              x' IN s
                                              ==> (!p2'.
                                                       p2' IN t
                                                       ==> k (h (f x'))
                                                           p2' =
                                                           y
                                                       ==> f x = f x' /\
                                                           p2 = p2'))))) [9]
          proof
            assume !x. x IN s ==> h (f x) IN s /\ f (h (f x)) = f x [10];
            !y.
                y IN s
                ==> (?x.
                         x IN s /\ (?p2. p2 IN t /\ k (h (f x)) p2 = y)) /\
                    (!x.
                         x IN s
                         ==> (!p2.
                                  p2 IN t
                                  ==> k (h (f x)) p2 = y
                                  ==> (!x'.
                                           x' IN s
                                           ==> (!p2'.
                                                    p2' IN t
                                                    ==> k (h (f x'))
                                                        p2' =
                                                        y
                                                    ==> f x = f x' /\
                                                        p2 = p2')))) [11]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,10;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,10,11;
          (!x. x IN s ==> (!p2. p2 IN t ==> k (h (f x)) p2 IN s)) /\
          (!y.
               y IN s
               ==> (?x. x IN s /\ (?p2. p2 IN t /\ k (h (f x)) p2 = y)) /\
                   (!x.
                        x IN s
                        ==> (!p2.
                                 p2 IN t
                                 ==> k (h (f x)) p2 = y
                                 ==> (!x'.
                                          x' IN s
                                          ==> (!p2'.
                                                   p2' IN t
                                                   ==> k (h (f x')) p2' =
                                                       y
                                                   ==> f x = f x' /\
                                                       p2 = p2'))))) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FORALL_IN_IMAGE])),5,8,9;
          (!p1 p2. p1 IN IMAGE f s /\ p2 IN t ==> k (h p1) p2 IN s) /\
          (!y.
               y IN s
               ==> (?x. x IN s /\ (?p2. p2 IN t /\ k (h (f x)) p2 = y)) /\
                   (!p1 p2 p1' p2'.
                        p1 IN IMAGE f s /\
                        p2 IN t /\
                        k (h p1) p2 = y /\
                        p1' IN IMAGE f s /\
                        p2' IN t /\
                        k (h p1') p2' = y
                        ==> p1 = p1' /\ p2 = p2')) [13]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]),5,8,12;
          (!p1 p2. p1 IN IMAGE f s /\ p2 IN t ==> k (h p1) p2 IN s) /\
          (!y.
               y IN s
               ==> (?p1 p2.
                        (p1 IN IMAGE f s /\ p2 IN t) /\ k (h p1) p2 = y) /\
                   (!p1 p2 p1' p2'.
                        ((p1 IN IMAGE f s /\ p2 IN t) /\
                         k (h p1) p2 = y) /\
                        (p1' IN IMAGE f s /\ p2' IN t) /\
                        k (h p1') p2' = y
                        ==> p1 = p1' /\ p2 = p2')) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE]),5,8,13;
          (!p1 p2. p1,p2 IN IMAGE f s *_c t ==> k (h p1) p2 IN s) /\
          (!y.
               y IN s
               ==> (?x.
                        x IN IMAGE f s *_c t /\
                        (\(y,z). k (h y) z) x = y) /\
                   (!p1 p2 p1' p2'.
                        (p1,p2 IN IMAGE f s *_c t /\ k (h p1) p2 = y) /\
                        p1',p2' IN IMAGE f s *_c t /\
                        k (h p1') p2' = y
                        ==> p1,p2 = p1',p2')) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_CARD_MUL; EXISTS_PAIR_THM; PAIR_EQ]),5,8,14;
          (!x. x IN IMAGE f s *_c t ==> (\(y,z). k (h y) z) x IN s) /\
          (!y.
               y IN s
               ==> (?!x.
                        x IN IMAGE f s *_c t /\
                        (\(y,z). k (h y) z) x = y)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; FORALL_PAIR_THM]),5,8,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\(y,z). (k:A->C->A) ((h:B->A) y) z")),5,8,16;
        (?g. !y. y IN IMAGE f s ==> g y IN s /\ f (g y) = y)
        ==> (?f'.
                 (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
                 (!y.
                      y IN s
                      ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "h:B->A"))),5,7;
        (!y. y IN IMAGE f s ==> (?x. x IN s /\ f x = y))
        ==> (?f'.
                 (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
                 (!y.
                      y IN s
                      ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SURJECTIVE_ON_RIGHT_INVERSE]),5,17;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "!y. y IN IMAGE (f:A->B) s ==> ?x. x IN s /\\ f x = y") MP_TAC),5,6,18;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    !f'.
    (!x.
    x IN s
    ==> (!x'. x' IN t ==> f' x x' IN s /\ f (f' x x') = f x) /\
       (!y. y IN s /\ f y = f x ==> (?!x'. x' IN t /\ f' x x' = y)))
    ==> (?f'.
       (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
       (!y. y IN s ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "k:A->C->A")),3;
    (!x.
    ?f'.
    x IN s
    ==> (!x'. x' IN t ==> f' x' IN {z | z IN s /\ f z = f x}) /\
       (!y.
            y IN {z | z IN s /\ f z = f x}
            ==> (?!x. x IN t /\ f' x = y)))
    ==> (?f'.
    (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
    (!y. y IN s ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM; IN_ELIM_THM]),19;
    (!x.
    x IN s
    ==> (?f'.
        (!x'. x' IN t ==> f' x' IN {z | z IN s /\ f z = f x}) /\
        (!y.
             y IN {z | z IN s /\ f z = f x}
             ==> (?!x. x IN t /\ f' x = y))))
    ==> (?f'.
    (!x. x IN IMAGE f s *_c t ==> f' x IN s) /\
    (!y. y IN s ==> (?!x. x IN IMAGE f s *_c t /\ f' x = y))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM]),20;
    (!x. x IN s ==> t =_c {z | z IN s /\ f z = f x}) ==> IMAGE f s *_c t =_c s [22]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [eq_c]),21;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [CARD_EQ_SYM]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_DIFF_CONG = Miz3_inline.prove
 (`!(s:A->bool) s' (t:B->bool) t'.
        s' SUBSET s /\ t' SUBSET t /\
        s =_c t /\ s' =_c t' /\
        (INFINITE s ==> s' <_c s)
        ==> s DIFF s' =_c t DIFF t'`,
  ("@binding:Library/card.ml:1430:4:CARD_DIFF_CONG:0", {miz|!s (s' :A->bool) t (t' :B->bool).
    (s' :A->bool) SUBSET s /\
    (t' :B->bool) SUBSET t /\
    s =_c t /\
    (s' :A->bool) =_c (t' :B->bool) /\
    (INFINITE s ==> (s' :A->bool) <_c s)
    ==> s DIFF (s' :A->bool) =_c t DIFF (t' :B->bool) [1]
proof
  let s s' be A->bool;
  let t t' be B->bool;
  INFINITE s
  ==> s' SUBSET s /\
      t' SUBSET t /\
      s =_c t /\
      s' =_c t' /\
      (INFINITE s ==> s' <_c s)
  ==> s DIFF s' =_c t DIFF t' [2]
  proof
    assume INFINITE s [3];
    s' <_c s
    ==> s' =_c t'
    ==> s =_c t
    ==> t' SUBSET t
    ==> s' SUBSET s
    ==> s DIFF s' =_c t DIFF t' [4]
    proof
      assume s' <_c s [5];
      assume s' =_c t' [6];
      assume s =_c t [7];
      assume t' SUBSET t [8];
      assume s' SUBSET s [9];
      INFINITE t /\ t' <_c t [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_LT_CONG; CARD_INFINITE_CONG]),3,9,8,7,6,5;
      t DIFF t' =_c t [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_DIFF_ABSORB),3,9,8,7,6,5,10;
      t =_c t DIFF t' [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),3,9,8,7,6,5,11;
      s =_c t /\ t =_c t DIFF t' [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,8,7,6,5,12;
      s =_c t DIFF t' [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(t:B->bool)")),3,9,8,7,6,5,13;
      s DIFF s' =_c s /\ s =_c t DIFF t' [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DIFF_ABSORB]),3,9,8,7,6,5,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(s:A->bool)")),3,9,8,7,6,5,15;
    s' SUBSET s /\ t' SUBSET t /\ s =_c t /\ s' =_c t' /\ s' <_c s
    ==> s DIFF s' =_c t DIFF t' [16]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,16;
  ~INFINITE s
  ==> s' SUBSET s /\
      t' SUBSET t /\
      s =_c t /\
      s' =_c t' /\
      (INFINITE s ==> s' <_c s)
  ==> s DIFF s' =_c t DIFF t' [17]
  proof
    assume ~INFINITE s [18];
    s' =_c t'
    ==> s =_c t
    ==> t' SUBSET t
    ==> s' SUBSET s
    ==> s DIFF s' =_c t DIFF t' [19]
    proof
      assume s' =_c t' [20];
      assume s =_c t [21];
      assume t' SUBSET t [22];
      assume s' SUBSET s [23];
      s' =_c t'
      ==> s =_c t
      ==> t' SUBSET t
      ==> s' SUBSET s
      ==> FINITE s
      ==> s DIFF s' =_c t DIFF t' [24]
      proof
        assume s' =_c t' [25];
        assume s =_c t [26];
        assume t' SUBSET t [27];
        assume s' SUBSET s [28];
        assume FINITE s [29];
        FINITE t [30]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_FINITE_CONG]),29,28,27,26,25;
        FINITE t ==> s DIFF s' =_c t DIFF t' [31]
        proof
          assume FINITE t [32];
          CARD s - CARD s' = CARD t - CARD t' [33]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_EQ_CARD; FINITE_SUBSET]),29,28,27,26,25,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_EQ_CARD; FINITE_DIFF; CARD_DIFF]),29,28,27,26,25,32,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(t:B->bool)") ASSUME_TAC),29,28,27,26,25,30,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INFINITE])),18,23,22,21,20,24;
    s' SUBSET s /\ t' SUBSET t /\ s =_c t /\ s' =_c t'
    ==> s DIFF s' =_c t DIFF t' [34]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),18,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,34;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "INFINITE(s:A->bool)")),2,17;
|miz}));;

let EQ_C_BIJECTIONS_DISJOINT = Miz3_inline.prove
 (`!(s:A->bool) s' (t:B->bool) t'.
        DISJOINT s s' /\ DISJOINT t t'
        ==> (s =_c t /\ s' =_c t' <=>
             ?f g. (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                   (!x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
                   (!y. y IN t' ==> g y IN s' /\ f (g y) = y))`,
  ("@binding:Library/card.ml:1450:4:EQ_C_BIJECTIONS_DISJOINT:0", {miz|!(s:A->bool) s' (t:B->bool) t'. (DISJOINT s s' /\ DISJOINT t t'
==> (s =_c t /\ s' =_c t' <=>
     (exists f g.
          (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
          (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
          (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
          (forall y. y IN t' ==> g y IN s' /\ f (g y) = y))))
proof
  let s s' be A->bool;
  let t t' be B->bool;
  assume DISJOINT s s' /\ DISJOINT t t' [hyp];
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
  (exists f g.
       (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
       (forall y. y IN t' ==> g y IN s' /\ f (g y) = y))
  ==> (exists f g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
           (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
           (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [forward]
  proof
    forall f g f' g'.
        ((forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
        (forall x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
        (forall y. y IN t' ==> g' y IN s' /\ f' (g' y) = y)
        ==> (exists f g.
                 (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                 (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
                 (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
                 (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [sufficient3]
    proof
      let f be A->B;
      let g be B->A;
      let f' be A->B;
      let g' be B->A;
      assume ((forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
      (forall x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
      (forall y. y IN t' ==> g' y IN s' /\ f' (g' y) = y) [hyp2];
      take \x. if x IN s then f x else f' x;
      take \y. if y IN t then g y else g' y;
    qed by ASM SET_TAC [], hyp, hyp2;
    (exists f g.
         ((forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
          (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
         (exists f g.
              (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
              (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)))
    ==> (exists f g.
             (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
             (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
             (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
             (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [sufficient2] by REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM], sufficient3;
  qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient2;
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
       (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
       (forall y. y IN t' ==> g y IN s' /\ f (g y) = y))
  ==> (exists f g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
      (exists f g.
           (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
           (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [backward]
  proof
    (exists f g.
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
         (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
         (forall y. y IN t' ==> g y IN s' /\ f (g y) = y))
    ==> (exists f g.
             (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
             (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [first]
    proof
      now [sufficient4]
        let f be A->B;
        let g be B->A;
        thus (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
        (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
        (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)
        ==> (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) by MESON_TAC [], hyp;
      end;
    qed by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, sufficient4;
    (exists f g.
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
         (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
         (forall y. y IN t' ==> g y IN s' /\ f (g y) = y))
    ==> (exists f g.
             (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
             (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [second]
    proof
      now [sufficient5]
        let f be A->B;
        let g be B->A;
        thus (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
        (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
        (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)
        ==> (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
            (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) by MESON_TAC [], hyp;
      end;
    qed by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, sufficient5;
  qed by DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th)), hyp, first, second;
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y)) /\
  (exists f g.
       (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
       (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) <=>
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
       (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
       (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

let EQ_C_BIJECTIONS_SUBSETS = Miz3_inline.prove
 (`!(s:A->bool) s' (t:B->bool) t'.
        s' SUBSET s /\ t' SUBSET t
        ==> (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
             ?f g. (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                   IMAGE f s' = t' /\ IMAGE g t' = s')`,
  ("@binding:Library/card.ml:1469:4:EQ_C_BIJECTIONS_SUBSETS:0", {miz|!(s:A->bool) s' (t:B->bool) t'. (s' SUBSET s /\ t' SUBSET t
==> (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
     (exists f g.
          (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
          (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
          IMAGE f s' = t' /\
          IMAGE g t' = s')))
proof
  let s s' be A->bool;
  let t t' be B->bool;
  assume s' SUBSET s /\ t' SUBSET t [hyp];
  now [sufficient4]
    let f be A->B;
    let g be B->A;
    thus (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
    (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) /\
    (forall x. x IN s DIFF s' ==> f x IN t DIFF t' /\ g (f x) = x) /\
    (forall y. y IN t DIFF t' ==> g y IN s DIFF s' /\ f (g y) = y) <=>
    (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
    (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
    IMAGE f s' = t' /\
    IMAGE g t' = s' by ASM SET_TAC [], hyp;
  end;
  (exists f g.
       (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
       (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) /\
       (forall x. x IN s DIFF s' ==> f x IN t DIFF t' /\ g (f x) = x) /\
       (forall y. y IN t DIFF t' ==> g y IN s DIFF s' /\ f (g y) = y)) <=>
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
       IMAGE f s' = t' /\
       IMAGE g t' = s') [sufficient3] by REPEAT (then_ AP_TERM_TAC ABS_TAC), hyp, sufficient4;
  (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
   (exists f g.
        (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
        (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) /\
        (forall x. x IN s DIFF s' ==> f x IN t DIFF t' /\ g (f x) = x) /\
        (forall y. y IN t DIFF t' ==> g y IN s DIFF s' /\ f (g y) = y)))
  ==> (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
       (exists f g.
            (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
            IMAGE f s' = t' /\
            IMAGE g t' = s')) [sufficient2] by DISCH_THEN SUBST1_TAC, hyp, sufficient3;
  (DISJOINT s' (s DIFF s') /\ DISJOINT t' (t DIFF t')
   ==> (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
        (exists f g.
             (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
             (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) /\
             (forall x.
                  x IN s DIFF s' ==> f x IN t DIFF t' /\ g (f x) = x) /\
             (forall y.
                  y IN t DIFF t' ==> g y IN s DIFF s' /\ f (g y) = y))))
  ==> (s' =_c t' /\ s DIFF s' =_c t DIFF t' <=>
       (exists f g.
            (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
            IMAGE f s' = t' /\
            IMAGE g t' = s')) [sufficient] by REWRITE_TAC [SET_RULE `DISJOINT t (s DIFF t)`], sufficient2;
qed by W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) EQ_C_BIJECTIONS_DISJOINT))
        lhand) snd), hyp, sufficient;
|miz}));;

let EQ_C_BIJECTIONS_SUBSETS_LT = Miz3_inline.prove
 (`!(s:A->bool) s' (t:B->bool) t'.
        s' SUBSET s /\ t' SUBSET t /\ (INFINITE s ==> s' <_c s)
        ==> (s =_c t /\ s' =_c t' <=>
             ?f g. (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                   IMAGE f s' = t' /\ IMAGE g t' = s')`,
  ("@binding:Library/card.ml:1482:4:EQ_C_BIJECTIONS_SUBSETS_LT:0", {miz|!(s:A->bool) s' (t:B->bool) t'. (s' SUBSET s /\ t' SUBSET t /\ (INFINITE s ==> s' <_c s)
==> (s =_c t /\ s' =_c t' <=>
     (exists f g.
          (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
          (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
          IMAGE f s' = t' /\
          IMAGE g t' = s')))
proof
  let s s' be A->bool;
  let t t' be B->bool;
  assume s' SUBSET s /\ t' SUBSET t /\ (INFINITE s ==> s' <_c s) [hyp];
  now [forward]
    assume s =_c t /\ s' =_c t' [hyp2];
    thus exists f g.
        (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
        IMAGE f s' = t' /\
        IMAGE g t' = s'
    proof
      s' SUBSET s /\
      t' SUBSET t /\
      s =_c t /\
      s' =_c t' /\
      (INFINITE s ==> s' <_c s) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2;
      s DIFF s' =_c t DIFF t' [sufficient] by MATCH_MP_TAC CARD_DIFF_CONG, sufficient2;
    qed by ASM_SIMP_TAC [GSYM EQ_C_BIJECTIONS_SUBSETS], hyp, hyp2, sufficient;
  end;
  (exists f g.
       (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
       (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
       IMAGE f s' = t' /\
       IMAGE g t' = s')
  ==> s =_c t /\ s' =_c t' [backward]
  proof
    (exists f g.
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
         IMAGE f s' = t' /\
         IMAGE g t' = s')
    ==> s =_c t [first]
    proof
      now [sufficient4]
        let f be A->B;
        let g be B->A;
        thus (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
        IMAGE f s' = t' /\
        IMAGE g t' = s'
        ==> (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) by ASM SET_TAC [], hyp;
      end;
      (exists f g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
           IMAGE f s' = t' /\
           IMAGE g t' = s')
      ==> (exists f g.
               (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
               (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient3] by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, sufficient4;
    qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient3;
    (exists f g.
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
         IMAGE f s' = t' /\
         IMAGE g t' = s')
    ==> s' =_c t' [second]
    proof
      now [sufficient6]
        let f be A->B;
        let g be B->A;
        thus (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
        IMAGE f s' = t' /\
        IMAGE g t' = s'
        ==> (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
            (forall y. y IN t' ==> g y IN s' /\ f (g y) = y) by ASM SET_TAC [], hyp;
      end;
      (exists f g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
           IMAGE f s' = t' /\
           IMAGE g t' = s')
      ==> (exists f g.
               (forall x. x IN s' ==> f x IN t' /\ g (f x) = x) /\
               (forall y. y IN t' ==> g y IN s' /\ f (g y) = y)) [sufficient5] by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, sufficient6;
    qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient5;
  qed by DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th)), hyp, first, second;
qed by EQ_TAC, forward, backward;
|miz}));;

let EQ_C_BIJECTIONS_EXTEND = Miz3_inline.prove
 (`!(f:A->B) g (s:A->bool) s' (t:B->bool) t'.
        s SUBSET s' /\ t SUBSET t' /\ s' DIFF s =_c t' DIFF t /\
        (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> ?f' g'. (!x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
                    (!y. y IN t' ==> g' y IN s' /\ f' (g' y) = y) /\
                    (!x. x IN s ==> f' x = f x) /\
                    (!y. y IN t ==> g' y = g y)`,
  ("@binding:Library/card.ml:1496:4:EQ_C_BIJECTIONS_EXTEND:0", {miz|!(f:A->B) g s s' t t'. (s SUBSET s' /\
t SUBSET t' /\
s' DIFF s =_c t' DIFF t /\
(forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
(forall y. y IN t ==> g y IN s /\ f (g y) = y)
==> (exists f' g'.
         (forall x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
         (forall y. y IN t' ==> g' y IN s' /\ f' (g' y) = y) /\
         (forall x. x IN s ==> f' x = f x) /\
         (forall y. y IN t ==> g' y = g y)))
proof
  let f be A->B;
  let g be B->A;
  let s s' be A->bool;
  let t t' be B->bool;
  assume s SUBSET s' /\
  t SUBSET t' /\
  s' DIFF s =_c t' DIFF t /\
  (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
  (forall y. y IN t ==> g y IN s /\ f (g y) = y) [hyp];
  s SUBSET s' [part] by MESON_TAC, hyp;
  t SUBSET t' [part2] by MESON_TAC, hyp;
  s' DIFF s =_c t' DIFF t [part3] by MESON_TAC, hyp;
  forall x. x IN s ==> f x IN t /\ g (f x) = x [part4] by MESON_TAC, hyp;
  forall y. y IN t ==> g y IN s /\ f (g y) = y [part5] by MESON_TAC, hyp;
  forall f' g'.
      (forall x. x IN s' DIFF s ==> f' x IN t' DIFF t /\ g' (f' x) = x) /\
      (forall y. y IN t' DIFF t ==> g' y IN s' DIFF s /\ f' (g' y) = y)
      ==> (exists f' g'.
               (forall x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
               (forall y. y IN t' ==> g' y IN s' /\ f' (g' y) = y) /\
               (forall x. x IN s ==> f' x = f x) /\
               (forall y. y IN t ==> g' y = g y)) [sufficient2]
  proof
    let f' be A->B;
    let g' be B->A;
    assume (forall x. x IN s' DIFF s ==> f' x IN t' DIFF t /\ g' (f' x) = x) /\
    (forall y. y IN t' DIFF t ==> g' y IN s' DIFF s /\ f' (g' y) = y) [hyp2];
    forall x. x IN s' DIFF s ==> f' x IN t' DIFF t /\ g' (f' x) = x [part6] by MESON_TAC, hyp2;
    forall y. y IN t' DIFF t ==> g' y IN s' DIFF s /\ f' (g' y) = y [part7] by MESON_TAC, hyp2;
    take \x. if x IN s then f x else f' x;
    take \y. if y IN t then g y else g' y;
  qed by ASM SET_TAC [], part, part2, part4, part5, part6, part7;
  (exists f g.
       (forall x. x IN s' DIFF s ==> f x IN t' DIFF t /\ g (f x) = x) /\
       (forall y. y IN t' DIFF t ==> g y IN s' DIFF s /\ f (g y) = y))
  ==> (exists f' g'.
           (forall x. x IN s' ==> f' x IN t' /\ g' (f' x) = x) /\
           (forall y. y IN t' ==> g' y IN s' /\ f' (g' y) = y) /\
           (forall x. x IN s ==> f' x = f x) /\
           (forall y. y IN t ==> g' y = g y)) [sufficient] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EQ_C_BIJECTIONS])), part, part2, part3, part4, part5, sufficient;
|miz}));;

let EQ_C_INVOLUTION = Miz3_inline.prove
 (`!f s t:A->bool.
        (!x. x IN s ==> f x IN t) /\ (!x. x IN t ==> f x IN s) /\
        (!x. x IN s \/ x IN t ==> f(f x) = x)
        ==> s =_c t`,
  ("@binding:Library/card.ml:1514:4:EQ_C_INVOLUTION:0", {miz|!(f:A->A) s t. ((forall x. x IN s ==> f x IN t) /\
(forall x. x IN t ==> f x IN s) /\
(forall x. x IN s \/ x IN t ==> f (f x) = x)
==> s =_c t)
proof
  let f be A->A;
  let s t be A->bool;
  assume (forall x. x IN s ==> f x IN t) /\
  (forall x. x IN t ==> f x IN s) /\
  (forall x. x IN s \/ x IN t ==> f (f x) = x) [hyp];
  exists f g.
      (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
      (forall y. y IN t ==> g y IN s /\ f (g y) = y) [sufficient] by (REPEAT (EXISTS_TAC `f:A->A`) THEN ASM SET_TAC []), hyp;
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some more ad-hoc but useful theorems.                                     *)
(* ------------------------------------------------------------------------- *)

let CARD_MUL_LT_LEMMA = Miz3_inline.prove
 (`!s t:B->bool u. s <=_c t /\ t <_c u /\ INFINITE u ==> s *_c t <_c u`,
  ("@binding:Library/card.ml:1526:4:CARD_MUL_LT_LEMMA:0", {miz|(!(s :?159827->bool).
 (!(t :B->bool).
  (!(u :?159834->bool).
   s <=_c t /\ t <_c u /\ INFINITE u ==> s *_c t <_c u))) [1]
proof
  let s be ?159827->bool;
  let t be B->bool;
  let u be ?159834->bool;
  FINITE t ==> s <=_c t /\ t <_c u /\ INFINITE u ==> s *_c t <_c u [2]
  proof
    assume FINITE t [3];
    t <_c u ==> s <=_c t ==> INFINITE u ==> s *_c t <_c u [4]
    proof
      assume t <_c u [5];
      assume s <=_c t [6];
      u <=_c s *_c t ==> FINITE u [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CARD_LE_FINITE; CARD_MUL_FINITE]),3,6,5;
      ~(s *_c t <_c u) ==> ~INFINITE u [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARD_NOT_LT; INFINITE]),3,6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),3,6,5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3,4;
  ~FINITE t ==> s <=_c t /\ t <_c u /\ INFINITE u ==> s *_c t <_c u [9]
  proof
    assume ~FINITE t [10];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INFINITE; CARD_MUL_ABSORB_LE; CARD_LET_TRANS]),10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "FINITE(t:B->bool)")),2,9;
|miz}));;

let CARD_MUL_LT_INFINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool u. s <_c u /\ t <_c u /\ INFINITE u ==> s *_c t <_c u`,
  ("@binding:Library/card.ml:1535:4:CARD_MUL_LT_INFINITE:0", {miz|!(s:A->bool) (t:B->bool) (u:?159872->bool). (s <_c u /\ t <_c u /\ INFINITE u ==> s *_c t <_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be ?159872->bool;
  now [first]
    assume s <=_c t [hyp];
    thus s <_c u /\ t <_c u /\ INFINITE u ==> s *_c t <_c u by ASM_MESON_TAC [CARD_MUL_SYM; CARD_MUL_LT_LEMMA], hyp;
  end;
  now [second]
    assume t <=_c s [hyp2];
    thus s <_c u /\ t <_c u /\ INFINITE u ==> s *_c t <_c u
    proof
      assume s <_c u /\ t <_c u /\ INFINITE u [hyp3];
    qed by (TRANS_TAC CARD_LET_TRANS `t:B->bool *_c s:A->bool` THEN ASM_MESON_TAC [CARD_EQ_IMP_LE; CARD_MUL_SYM; CARD_MUL_LT_LEMMA]), hyp2, hyp3;
  end;
qed by DISJ_CASES_TAC
  (ISPECL [`s:A->bool`; `t:B->bool`] CARD_LE_TOTAL), first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cantor's theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let CANTOR_THM = Miz3_inline.prove
 (`!s:A->bool. s <_c {t | t SUBSET s}`,
  ("@binding:Library/card.ml:1547:4:CANTOR_THM:0", {miz|!(s:A->bool). (s <_c {t | t SUBSET s})
proof
  let s be A->bool;
  s <=_c {t | t SUBSET s} /\ ~({t | t SUBSET s} <=_c s) [sufficient]
  proof
    thus s <=_c {t | t SUBSET s}
    proof
      exists f.
          (forall x. x IN s ==> f x IN {t | t SUBSET s}) /\
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient5]
      proof
        take ((=) :A->A->bool);
      qed by (REWRITE_TAC [FUN_EQ_THM; IN_ELIM_THM; SUBSET; IN] THEN MESON_TAC []);
    qed by REWRITE_TAC [le_c], sufficient5;
    thus ~({t | t SUBSET s} <=_c s)
    proof
      forall g. ~(forall x. x SUBSET s ==> (exists y. y IN s /\ g y = x)) [sufficient3]
      proof
        let g be A->A->bool;
        ((\x. s x /\ ~g x x) SUBSET s
         ==> (exists y. y IN s /\ g y = (\x. s x /\ ~g x x)))
        ==> false [sufficient4] by (REWRITE_TAC [SUBSET; IN; FUN_EQ_THM] THEN MESON_TAC []);
      qed by DISCH_THEN ((o) MP_TAC (SPEC `\x:A. s(x) /\ ~(g x x)`)), sufficient4;
      ~(exists g. forall x. x SUBSET s ==> (exists y. y IN s /\ g y = x)) [sufficient2] by REWRITE_TAC [NOT_EXISTS_THM], sufficient3;
    qed by REWRITE_TAC [LE_C; IN_ELIM_THM; SURJECTIVE_RIGHT_INVERSE], sufficient2;
  end;
qed by REWRITE_TAC [lt_c], sufficient;
|miz}));;

let CANTOR_THM_UNIV = Miz3_inline.prove
 (`(UNIV:A->bool) <_c (UNIV:(A->bool)->bool)`,
  ("@binding:Library/card.ml:1557:4:CANTOR_THM_UNIV:0", {miz|(:A) <_c (:A->bool)
proof
  (:A) <_c {t | t SUBSET (:A)} <=> (:A) <_c (:A->bool) [sufficient2] by (AP_TERM_TAC THEN REWRITE_TAC [EXTENSION; SUBSET; IN_UNIV; IN_ELIM_THM]);
  (:A) <_c {t | t SUBSET (:A)} ==> (:A) <_c (:A->bool) [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by MP_TAC (ISPEC `UNIV:A->bool` CANTOR_THM), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about countability.                                                *)
(* ------------------------------------------------------------------------- *)

let NUM_COUNTABLE = Miz3_inline.prove
 (`COUNTABLE(:num)`,
  ("@binding:Library/card.ml:1567:4:NUM_COUNTABLE:0", {miz|COUNTABLE (:num) by REWRITE_TAC [COUNTABLE; ge_c; CARD_LE_REFL];
|miz}));;

let COUNTABLE_ALT = Miz3_inline.prove
 (`!s. COUNTABLE s <=> s <=_c (:num)`,
  ("@binding:Library/card.ml:1571:4:COUNTABLE_ALT:0", {miz|!(s:?159946->bool). (COUNTABLE s <=> s <=_c (:num)) by REWRITE_TAC [COUNTABLE; ge_c];
|miz}));;

let COUNTABLE_CASES = Miz3_inline.prove
 (`!s. COUNTABLE s <=> FINITE s \/ s =_c (:num)`,
  ("@binding:Library/card.ml:1575:4:COUNTABLE_CASES:0", {miz|!(s:?159960->bool). (COUNTABLE s <=> FINITE s \/ s =_c (:num)) by REWRITE_TAC [COUNTABLE_ALT; FINITE_CARD_LT; CARD_LE_LT];
|miz}));;

let CARD_LE_COUNTABLE = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE t /\ s <=_c t ==> COUNTABLE s`,
  ("@binding:Library/card.ml:1579:4:CARD_LE_COUNTABLE:0", {miz|!(s:?159988->bool) (t:A->bool). (COUNTABLE t /\ s <=_c t ==> COUNTABLE s)
proof
  (!(s :?159988->bool).
   (!(t :A->bool). t <=_c (:num) /\ s <=_c t ==> s <=_c (:num))) [sufficient]
  proof
    let s be ?159988->bool;
    let t be A->bool;
    assume t <=_c (:num) /\ s <=_c t [hyp];
  qed by (TRANS_TAC CARD_LE_TRANS `t:A->bool` THEN ASM_REWRITE_TAC []), hyp;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let CARD_EQ_COUNTABLE = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE t /\ s =_c t ==> COUNTABLE s`,
  ("@binding:Library/card.ml:1584:4:CARD_EQ_COUNTABLE:0", {miz|!(s:?160009->bool) (t:A->bool). (COUNTABLE t /\ s =_c t ==> COUNTABLE s) by (REWRITE_TAC [GSYM CARD_LE_ANTISYM] THEN MESON_TAC [CARD_LE_COUNTABLE]);
|miz}));;

let CARD_COUNTABLE_CONG = Miz3_inline.prove
 (`!s t. s =_c t ==> (COUNTABLE s <=> COUNTABLE t)`,
  ("@binding:Library/card.ml:1588:4:CARD_COUNTABLE_CONG:0", {miz|!(s:?160026->bool) (t:?160027->bool). (s =_c t ==> (COUNTABLE s <=> COUNTABLE t)) by (REWRITE_TAC [GSYM CARD_LE_ANTISYM] THEN MESON_TAC [CARD_LE_COUNTABLE]);
|miz}));;

let COUNTABLE_SUBSET = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE t /\ s SUBSET t ==> COUNTABLE s`,
  ("@binding:Library/card.ml:1592:4:COUNTABLE_SUBSET:0", {miz|!(s:A->bool) t. (COUNTABLE t /\ s SUBSET t ==> COUNTABLE s)
proof
  forall s (t :A->bool).
      (t :A->bool) <=_c (:num) /\ s SUBSET (t :A->bool) ==> s <=_c (:num) [sufficient]
  proof
    let s t be A->bool;
    assume t <=_c (:num) /\ s SUBSET t [hyp];
  qed by (TRANS_TAC CARD_LE_TRANS `t:A->bool` THEN ASM_SIMP_TAC [CARD_LE_SUBSET]), hyp;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_RESTRICT = Miz3_inline.prove
 (`!s P. COUNTABLE s ==> COUNTABLE {x | x IN s /\ P x}`,
  ("@binding:Library/card.ml:1598:4:COUNTABLE_RESTRICT:0", {miz|!(s:?160078->bool) P. (COUNTABLE s ==> COUNTABLE {x | x IN s /\ P x})
proof
  let s P be ?160078->bool;
  {x | x IN s /\ P x} SUBSET s [sufficient] by SET_TAC [];
qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient;
|miz}));;

let COUNTABLE_SUBSET_NUM = Miz3_inline.prove
 (`!s:num->bool. COUNTABLE s`,
  ("@binding:Library/card.ml:1604:4:COUNTABLE_SUBSET_NUM:0", {miz|!(s:num->bool). (COUNTABLE s) by MESON_TAC [NUM_COUNTABLE; COUNTABLE_SUBSET; SUBSET_UNIV];
|miz}));;

let FINITE_IMP_COUNTABLE = Miz3_inline.prove
 (`!s. FINITE s ==> COUNTABLE s`,
  ("@binding:Library/card.ml:1608:4:FINITE_IMP_COUNTABLE:0", {miz|!(s:?160103->bool). (FINITE s ==> COUNTABLE s) by SIMP_TAC [FINITE_CARD_LT; lt_c; COUNTABLE; ge_c];
|miz}));;

let CARD_LE_COUNTABLE_INFINITE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool). COUNTABLE s /\ INFINITE t ==> s <=_c t`,
  ("@binding:Library/card.ml:1612:4:CARD_LE_COUNTABLE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool). (COUNTABLE s /\ INFINITE t ==> s <=_c t) by REWRITE_TAC [COUNTABLE; ge_c; INFINITE_CARD_LE; CARD_LE_TRANS];
|miz}));;

let CARD_LT_COUNTABLE_UNCOUNTABLE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
        COUNTABLE s /\ ~COUNTABLE t ==> s <_c t`,
  ("@binding:Library/card.ml:1616:4:CARD_LT_COUNTABLE_UNCOUNTABLE:0", {miz|!(s:A->bool) (t:B->bool). (COUNTABLE s /\ ~COUNTABLE t ==> s <_c t) by REWRITE_TAC [COUNTABLE; ge_c; CARD_NOT_LE; CARD_LET_TRANS];
|miz}));;

let COUNTABLE_IMAGE = Miz3_inline.prove
 (`!f:A->B s. COUNTABLE s ==> COUNTABLE (IMAGE f s)`,
  ("@binding:Library/card.ml:1621:4:COUNTABLE_IMAGE:0", {miz|!(f:A->B) s. (COUNTABLE s ==> COUNTABLE (IMAGE f s))
proof
  (!(f :A->B). forall s. s <=_c (:num) ==> IMAGE f s <=_c (:num)) [sufficient]
  proof
    let f be A->B;
    let s be A->bool;
    assume s <=_c (:num) [hyp];
  qed by (TRANS_TAC CARD_LE_TRANS `s:A->bool` THEN ASM_SIMP_TAC [CARD_LE_IMAGE]), hyp;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_IMAGE_INJ_GENERAL = Miz3_inline.prove
 (`!(f:A->B) A s.
        (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y) /\
        COUNTABLE A
        ==> COUNTABLE {x | x IN s /\ f(x) IN A}`,
  ("@binding:Library/card.ml:1627:4:COUNTABLE_IMAGE_INJ_GENERAL:0", {miz|!(f:A->B) A s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ COUNTABLE A
==> COUNTABLE {x | x IN s /\ f x IN A})
proof
  let f be A->B;
  let A be B->bool;
  let s be A->bool;
  assume (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ COUNTABLE A [hyp];
  forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [part] by MESON_TAC, hyp;
  COUNTABLE A [part2] by MESON_TAC, hyp;
  (exists g. forall x. x IN s ==> g (f x) = x)
  ==> COUNTABLE {x | x IN s /\ f x IN A} [sufficient]
  proof
    assume exists g. forall x. x IN s ==> g (f x) = x [given];
    consider g such that forall x. x IN s ==> g (f x) = x [given_fact] by MESON_TAC, given;
    exists t. COUNTABLE t /\ {x | x IN s /\ f x IN A} SUBSET t [sufficient2]
    proof
      take IMAGE g A;
    qed by (ASM_SIMP_TAC [COUNTABLE_IMAGE] THEN ASM SET_TAC []), part2, given_fact;
  qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE])), part, part2, sufficient;
|miz}));;

let COUNTABLE_IMAGE_INJ_EQ = Miz3_inline.prove
 (`!(f:A->B) s.
        (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y))
        ==> (COUNTABLE(IMAGE f s) <=> COUNTABLE s)`,
  ("@binding:Library/card.ml:1638:4:COUNTABLE_IMAGE_INJ_EQ:0", {miz|!(f:A->B) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> (COUNTABLE (IMAGE f s) <=> COUNTABLE s))
proof
  let f be A->B;
  let s be A->bool;
  assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp];
  COUNTABLE (IMAGE f s) ==> COUNTABLE s [forward]
  proof
    COUNTABLE {x | x IN s /\ f x IN IMAGE f s} <=> COUNTABLE s [sufficient4] by (AP_TERM_TAC THEN SET_TAC []);
    COUNTABLE {x | x IN s /\ f x IN IMAGE f s} ==> COUNTABLE s [sufficient3] by MATCH_MP_TAC EQ_IMP, sufficient4;
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
    COUNTABLE (IMAGE f s)
    ==> COUNTABLE s [sufficient2] by DISCH_THEN ((o) MP_TAC (MATCH_MP COUNTABLE_IMAGE_INJ_GENERAL)), sufficient3;
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    ==> COUNTABLE (IMAGE f s)
    ==> COUNTABLE s [sufficient] by REWRITE_TAC [IMP_IMP], sufficient2;
  qed by MATCH_MP_TAC, sufficient, hyp;
  COUNTABLE s ==> COUNTABLE (IMAGE f s) [backward] by ASM_SIMP_TAC [COUNTABLE_IMAGE];
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_IMAGE_INJ = Miz3_inline.prove
 (`!(f:A->B) A.
        (!x y. (f(x) = f(y)) ==> (x = y)) /\
         COUNTABLE A
         ==> COUNTABLE {x | f(x) IN A}`,
  ("@binding:Library/card.ml:1647:4:COUNTABLE_IMAGE_INJ:0", {miz|!(f:A->B) A. ((forall x y. f x = f y ==> x = y) /\ COUNTABLE A
==> COUNTABLE {x | f x IN A})
proof
  let f be A->B;
  let A be B->bool;
  ((forall x y. x IN (:A) /\ y IN (:A) /\ f x = f y ==> x = y) /\
   COUNTABLE A
   ==> COUNTABLE {x | x IN (:A) /\ f x IN A})
  ==> (forall x y. f x = f y ==> x = y) /\ COUNTABLE A
  ==> COUNTABLE {x | f x IN A} [sufficient] by REWRITE_TAC [IN_UNIV];
qed by MP_TAC
  (SPECL
     [`f:A->B`; `A:B->bool`; `UNIV:A->bool`]
     COUNTABLE_IMAGE_INJ_GENERAL), sufficient;
|miz}));;

let COUNTABLE_EMPTY = Miz3_inline.prove
 (`COUNTABLE {}`,
  ("@binding:Library/card.ml:1656:4:COUNTABLE_EMPTY:0", {miz|(COUNTABLE :(?160352->bool)->bool) {} by SIMP_TAC [FINITE_IMP_COUNTABLE; FINITE_RULES];
|miz}));;

let COUNTABLE_INTER = Miz3_inline.prove
 (`!s t. COUNTABLE s \/ COUNTABLE t ==> COUNTABLE (s INTER t)`,
  ("@binding:Library/card.ml:1660:4:COUNTABLE_INTER:0", {miz|!(s:?160382->bool) t. (COUNTABLE s \/ COUNTABLE t ==> COUNTABLE (s INTER t))
proof
  (!(s :?160382->bool).
   forall t.
       (COUNTABLE s ==> COUNTABLE (s INTER t)) /\
       (COUNTABLE t ==> COUNTABLE (s INTER t))) [sufficient]
  proof
    let s t be ?160382->bool;
    thus COUNTABLE s ==> COUNTABLE (s INTER t)
    proof
      s INTER t SUBSET s [sufficient3] by SET_TAC [];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient3;
    thus COUNTABLE t ==> COUNTABLE (s INTER t)
    proof
      s INTER t SUBSET t [sufficient2] by SET_TAC [];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient2;
  end;
qed by REWRITE_TAC [TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`], sufficient;
|miz}));;

let COUNTABLE_UNION_IMP = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE s /\ COUNTABLE t ==> COUNTABLE(s UNION t)`,
  ("@binding:Library/card.ml:1667:4:COUNTABLE_UNION_IMP:0", {miz|!(s:A->bool) t. (COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s UNION t))
proof
  (!(s :A->bool).
   forall t. s <=_c (:num) /\ t <=_c (:num) ==> s UNION t <=_c (:num)) [sufficient]
  proof
    let s t be A->bool;
    assume s <=_c (:num) /\ t <=_c (:num) [hyp];
    s UNION t <=_c s +_c t /\ s +_c t <=_c (:num) [sufficient2] by ASM_SIMP_TAC [CARD_ADD2_ABSORB_LE; num_INFINITE; UNION_LE_ADD_C], hyp;
  qed by TRANS_TAC CARD_LE_TRANS `(s:A->bool) +_c (t:A->bool)`, hyp, sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_UNION = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE(s UNION t) <=> COUNTABLE s /\ COUNTABLE t`,
  ("@binding:Library/card.ml:1673:4:COUNTABLE_UNION:0", {miz|!(s:A->bool) t. (COUNTABLE (s UNION t) <=> COUNTABLE s /\ COUNTABLE t)
proof
  let s t be A->bool;
  COUNTABLE (s UNION t) ==> COUNTABLE s /\ COUNTABLE t [forward]
  proof
    COUNTABLE (s UNION t) ==> COUNTABLE s [first]
    proof
      s SUBSET s UNION t [sufficient] by SET_TAC [];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient;
    COUNTABLE (s UNION t) ==> COUNTABLE t [second]
    proof
      t SUBSET s UNION t [sufficient2] by SET_TAC [];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient2;
  qed by DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th)), first, second;
  COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s UNION t) [backward] by REWRITE_TAC [COUNTABLE_UNION_IMP];
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_SING = Miz3_inline.prove
 (`!x. COUNTABLE {x}`,
  ("@binding:Library/card.ml:1680:4:COUNTABLE_SING:0", {miz|!(x:?160447). (COUNTABLE {x}) by SIMP_TAC [FINITE_IMP_COUNTABLE; FINITE_SING];
|miz}));;

let COUNTABLE_INSERT = Miz3_inline.prove
 (`!x s. COUNTABLE(x INSERT s) <=> COUNTABLE s`,
  ("@binding:Library/card.ml:1684:4:COUNTABLE_INSERT:0", {miz|!(x:?160476) s. (COUNTABLE (x INSERT s) <=> COUNTABLE s) by (ONCE_REWRITE_TAC [SET_RULE `x INSERT s = {x} UNION s`] THEN REWRITE_TAC [COUNTABLE_UNION; COUNTABLE_SING]);
|miz}));;

let COUNTABLE_DELETE = Miz3_inline.prove
 (`!x:A s. COUNTABLE(s DELETE x) <=> COUNTABLE s`,
  ("@binding:Library/card.ml:1689:4:COUNTABLE_DELETE:0", {miz|!x (s :A->bool).
    COUNTABLE ((s :A->bool) DELETE x) = COUNTABLE (s :A->bool) [1]
proof
  let x be A;
  let s be A->bool;
  x IN s ==> COUNTABLE (s DELETE x) = COUNTABLE s [2]
  proof
    assume x IN s [3];
    COUNTABLE (s DELETE x) = COUNTABLE (x INSERT (s DELETE x)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COUNTABLE_INSERT]),3;
    x INSERT (s DELETE x) = s [5]
      by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),3;
    COUNTABLE (x INSERT (s DELETE x)) = COUNTABLE s [6]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,5;
    COUNTABLE (s DELETE x) = COUNTABLE (x INSERT (s DELETE x)) /\
    COUNTABLE (x INSERT (s DELETE x)) = COUNTABLE s [7]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,6;
    ?y. COUNTABLE (s DELETE x) = y /\ y = COUNTABLE s [8]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "COUNTABLE((x:A) INSERT (s DELETE x))")),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),3,8;
  ~(x IN s) ==> COUNTABLE (s DELETE x) = COUNTABLE s [9]
  proof
    assume ~(x IN s) [10];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SET_RULE (parse_term "~(x IN s) ==> s DELETE x = s")]),10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(x:A) IN s")),2,9;
|miz}));;

let COUNTABLE_DIFF_FINITE = Miz3_inline.prove
 (`!s t. FINITE s ==> (COUNTABLE(t DIFF s) <=> COUNTABLE t)`,
  ("@binding:Library/card.ml:1697:4:COUNTABLE_DIFF_FINITE:0", {miz|!(s:?160552->bool) t. (FINITE s ==> (COUNTABLE (t DIFF s) <=> COUNTABLE t))
proof
  (!(t :?160552->bool). COUNTABLE (t DIFF {}) <=> COUNTABLE t) /\
  (forall x s.
       (!(t :?160552->bool). COUNTABLE (t DIFF s) <=> COUNTABLE t) /\
       ~(x IN s) /\
       FINITE s
       ==> (!(t :?160552->bool).
            COUNTABLE (t DIFF x INSERT s) <=> COUNTABLE t)) [sufficient2] by SIMP_TAC
    [DIFF_EMPTY;
    SET_RULE `s DIFF (x INSERT t) = (s DIFF t) DELETE x`;
    COUNTABLE_DELETE];
  (!(s :?160552->bool).
   FINITE s ==> (forall t. COUNTABLE (t DIFF s) <=> COUNTABLE t)) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let COUNTABLE_DIFF = Miz3_inline.prove
 (`!s t:A->bool. COUNTABLE s ==> COUNTABLE(s DIFF t)`,
  ("@binding:Library/card.ml:1704:4:COUNTABLE_DIFF:0", {miz|!(s:A->bool) t. (COUNTABLE s ==> COUNTABLE (s DIFF t)) by MESON_TAC [COUNTABLE_SUBSET; SET_RULE `s DIFF t SUBSET s`];
|miz}));;

let COUNTABLE_CROSS = Miz3_inline.prove
 (`!s t. COUNTABLE s /\ COUNTABLE t ==> COUNTABLE(s CROSS t)`,
  ("@binding:Library/card.ml:1708:4:COUNTABLE_CROSS:0", {miz|!(s:?160601->bool) (t:?160603->bool). (COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s CROSS t)) by (REWRITE_TAC [COUNTABLE; ge_c; CROSS; GSYM mul_c] THEN SIMP_TAC [CARD_MUL2_ABSORB_LE; num_INFINITE]);
|miz}));;

let COUNTABLE_AS_IMAGE_SUBSET = Miz3_inline.prove
 (`!s. COUNTABLE s ==> ?f. s SUBSET (IMAGE f (:num))`,
  ("@binding:Library/card.ml:1713:4:COUNTABLE_AS_IMAGE_SUBSET:0", {miz|!(s:?160629->bool). (COUNTABLE s ==> (exists f. s SUBSET IMAGE f (:num))) by (REWRITE_TAC [COUNTABLE; ge_c; LE_C; SUBSET; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let COUNTABLE_AS_IMAGE_SUBSET_EQ = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE s <=> ?f. s SUBSET (IMAGE f (:num))`,
  ("@binding:Library/card.ml:1717:4:COUNTABLE_AS_IMAGE_SUBSET_EQ:0", {miz|!(s:A->bool). (COUNTABLE s <=> (exists f. s SUBSET IMAGE f (:num))) by (REWRITE_TAC [COUNTABLE; ge_c; LE_C; SUBSET; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let COUNTABLE_AS_IMAGE = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE s /\ ~(s = {}) ==> ?f. s = IMAGE f (:num)`,
  ("@binding:Library/card.ml:1721:4:COUNTABLE_AS_IMAGE:0", {miz|!(s:A->bool). (COUNTABLE s /\ ~(s = {}) ==> (exists f. s = IMAGE f (:num)))
proof
  let s be A->bool;
  assume COUNTABLE s /\ ~(s = {}) [hyp];
  COUNTABLE s [part] by MESON_TAC, hyp;
  ~(s = {}) [part2] by MESON_TAC, hyp;
  now [sufficient]
    let a be A;
    assume a IN s [hyp2];
    thus exists f. s = IMAGE f (:num)
    proof
      exists f. s SUBSET IMAGE f (:num) [fact] by MATCH_MP COUNTABLE_AS_IMAGE_SUBSET, part;
      (exists f. s SUBSET IMAGE f (:num)) ==> (exists f. s = IMAGE f (:num)) [sufficient2]
      proof
        assume exists f. s SUBSET IMAGE f (:num) [given];
        consider f such that s SUBSET IMAGE f (:num) [given_fact] by MESON_TAC, given;
        take \n. if f n IN s then f n else a;
      qed by ASM SET_TAC [], hyp2, given_fact;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC `a:A`)
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient;
|miz}));;

let FORALL_COUNTABLE_AS_IMAGE = Miz3_inline.prove
 (`(!d. COUNTABLE d ==> P d) <=> P {} /\ (!f. P(IMAGE f (:num)))`,
  ("@binding:Library/card.ml:1730:4:FORALL_COUNTABLE_AS_IMAGE:0", {miz|parameter P be (?160718->bool)->bool;
(forall d. COUNTABLE d ==> P d) <=>
P {} /\ (forall f. P (IMAGE f (:num))) by MESON_TAC
  [COUNTABLE_AS_IMAGE; COUNTABLE_IMAGE; NUM_COUNTABLE; COUNTABLE_EMPTY];
|miz}));;

let COUNTABLE_AS_INJECTIVE_IMAGE = Miz3_inline.prove
 (`!s. COUNTABLE s /\ INFINITE s
       ==> ?f. s = IMAGE f (:num) /\ (!m n. f(m) = f(n) ==> m = n)`,
  ("@binding:Library/card.ml:1735:4:COUNTABLE_AS_INJECTIVE_IMAGE:0", {miz|!(s:?160757->bool). (COUNTABLE s /\ INFINITE s
==> (exists f. s = IMAGE f (:num) /\ (forall m n. f m = f n ==> m = n)))
proof
  let s be ?160757->bool;
  forall f.
      (forall x. x IN (:num) ==> f x IN s) /\
      (forall y. y IN s ==> (existsunique x. x IN (:num) /\ f x = y))
      ==> (forall m n. f m = f n ==> m = n) /\ s = IMAGE f (:num) [sufficient4] by SET_TAC [];
  (exists f.
       (forall x. x IN (:num) ==> f x IN s) /\
       (forall y. y IN s ==> (existsunique x. x IN (:num) /\ f x = y)))
  ==> (exists f. (forall m n. f m = f n ==> m = n) /\ s = IMAGE f (:num)) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
  (:num) <=_c s /\ s <=_c (:num)
  ==> (exists f. (forall m n. f m = f n ==> m = n) /\ s = IMAGE f (:num)) [sufficient2] by REWRITE_TAC [CARD_LE_ANTISYM; eq_c], sufficient3;
  INFINITE s /\ COUNTABLE s
  ==> (exists f. (forall m n. f m = f n ==> m = n) /\ s = IMAGE f (:num)) [sufficient] by REWRITE_TAC [INFINITE_CARD_LE; COUNTABLE; ge_c], sufficient2;
qed by ONCE_REWRITE_TAC [CONJ_SYM], sufficient;
|miz}));;

let COUNTABLE_AS_IMAGE_NUM_SUBSET,COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET =
 ((Miz3_inline.theorem "@binding:Library/card.ml:1743:4:COUNTABLE_AS_IMAGE_NUM_SUBSET:0" {miz|!s. COUNTABLE s = (?(f :num->A). ?k. s = IMAGE f k) [1]
proof
  !s.
      COUNTABLE s = (?(f :num->A). ?k. s = IMAGE f k) /\
      COUNTABLE s =
      (?(f :num->A).
       ?k.
           s = IMAGE f k /\
           (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [2]
  proof
    let s be A->bool;
    (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))
    ==> (?(f :num->A). ?k. s = IMAGE f k) [3] by MESON_TAC [];
    (?(f :num->A). ?k. s = IMAGE f k) ==> COUNTABLE s [4]
      from SIMP_TAC [LEFT_IMP_EXISTS_THM; COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM];
    COUNTABLE s
    ==> (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [5]
    proof
      assume COUNTABLE s [6];
      FINITE s
      ==> (?(f :num->A).
           ?k.
               s = IMAGE f k /\
               (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [7]
      proof
        assume FINITE s [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_INDEX_NUMBERS]),6,8;
      ~FINITE s
      ==> (?(f :num->A).
           ?k.
               s = IMAGE f k /\
               (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [9]
      proof
        assume ~FINITE s [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COUNTABLE_AS_INJECTIVE_IMAGE; INFINITE]),6,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),6,7,9;
    ((?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))
    ==> (?(f :num->A). ?k. s = IMAGE f k)) /\
    ((?(f :num->A). ?k. s = IMAGE f k) ==> COUNTABLE s) /\
    (COUNTABLE s
    ==> (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))) [11]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),3,4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> q) /\\ (q ==> p) /\\ (p ==> r) ==> (p <=> q) /\\ (p <=> r)"))),11;
  (!s. COUNTABLE s = (?(f :num->A). ?k. s = IMAGE f k)) /\
  (!s.
       COUNTABLE s =
       (?(f :num->A).
        ?k.
            s = IMAGE f k /\
            (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!s. COUNTABLE s <=> ?(f:num->A) k. s = IMAGE f k) /\\\n   (!s. COUNTABLE s <=>\n       ?(f:num->A) k. s = IMAGE f k /\\\n                      (!m n. m IN k /\\ n IN k /\\ f m = f n ==> m = n))") (ACCEPT_TAC o CONJUNCT1)),12;
|miz}),(Miz3_inline.theorem "@binding:Library/card.ml:1743:34:COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET:0" {miz|!s.
    COUNTABLE s =
    (?(f :num->A).
     ?k.
         s = IMAGE f k /\
         (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [1]
proof
  !s.
      COUNTABLE s = (?(f :num->A). ?k. s = IMAGE f k) /\
      COUNTABLE s =
      (?(f :num->A).
       ?k.
           s = IMAGE f k /\
           (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [2]
  proof
    let s be A->bool;
    (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))
    ==> (?(f :num->A). ?k. s = IMAGE f k) [3] by MESON_TAC [];
    (?(f :num->A). ?k. s = IMAGE f k) ==> COUNTABLE s [4]
      from SIMP_TAC [LEFT_IMP_EXISTS_THM; COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM];
    COUNTABLE s
    ==> (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [5]
    proof
      assume COUNTABLE s [6];
      FINITE s
      ==> (?(f :num->A).
           ?k.
               s = IMAGE f k /\
               (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [7]
      proof
        assume FINITE s [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_INDEX_NUMBERS]),6,8;
      ~FINITE s
      ==> (?(f :num->A).
           ?k.
               s = IMAGE f k /\
               (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n)) [9]
      proof
        assume ~FINITE s [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COUNTABLE_AS_INJECTIVE_IMAGE; INFINITE]),6,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "FINITE(s:A->bool)")),6,7,9;
    ((?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))
    ==> (?(f :num->A). ?k. s = IMAGE f k)) /\
    ((?(f :num->A). ?k. s = IMAGE f k) ==> COUNTABLE s) /\
    (COUNTABLE s
    ==> (?(f :num->A).
    ?k. s = IMAGE f k /\ (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))) [11]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),3,4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> q) /\\ (q ==> p) /\\ (p ==> r) ==> (p <=> q) /\\ (p <=> r)"))),11;
  (!s. COUNTABLE s = (?(f :num->A). ?k. s = IMAGE f k)) /\
  (!s.
       COUNTABLE s =
       (?(f :num->A).
        ?k.
            s = IMAGE f k /\
            (!m n. m IN k /\ n IN k /\ f m = f n ==> m = n))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!s. COUNTABLE s <=> ?(f:num->A) k. s = IMAGE f k) /\\\n   (!s. COUNTABLE s <=>\n       ?(f:num->A) k. s = IMAGE f k /\\\n                      (!m n. m IN k /\\ n IN k /\\ f m = f n ==> m = n))") (ACCEPT_TAC o CONJUNCT2)),12;
|miz}));;

let COUNTABLE_UNIONS = Miz3_inline.prove
 (`!A:(A->bool)->bool.
        COUNTABLE A /\ (!s. s IN A ==> COUNTABLE s)
        ==> COUNTABLE (UNIONS A)`,
  ("@binding:Library/card.ml:1759:4:COUNTABLE_UNIONS:0", {miz|!(A:(A->bool)->bool). (COUNTABLE A /\ (forall s. s IN A ==> COUNTABLE s)
==> COUNTABLE (UNIONS A))
proof
  (!(A :(A->bool)->bool).
   A <=_c (:num) /\ (forall s. s IN A ==> s <=_c (:num))
   ==> UNIONS A <=_c (:num)) [sufficient]
  proof
    let A be (A->bool)->bool;
    assume A <=_c (:num) /\ (forall s. s IN A ==> s <=_c (:num)) [hyp];
    INFINITE (:num) /\
    A <=_c (:num) /\
    (forall s. s IN A ==> s <=_c (:num)) [sufficient2] by ASM_REWRITE_TAC [num_INFINITE], hyp;
  qed by MATCH_MP_TAC CARD_LE_UNIONS, sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_PRODUCT_DEPENDENT = Miz3_inline.prove
 (`!f:A->B->C s t.
        COUNTABLE s /\ (!x. x IN s ==> COUNTABLE(t x))
        ==> COUNTABLE {f x y | x IN s /\ y IN (t x)}`,
  ("@binding:Library/card.ml:1766:4:COUNTABLE_PRODUCT_DEPENDENT:0", {miz|!(f:A->B->C) s t. (COUNTABLE s /\ (forall x. x IN s ==> COUNTABLE (t x))
==> COUNTABLE {f x y | x IN s /\ y IN t x})
proof
  let f be A->B->C;
  let s be A->bool;
  let t be A->B->bool;
  assume COUNTABLE s /\ (forall x. x IN s ==> COUNTABLE (t x)) [hyp];
  {f x y | x IN s /\ y IN t x} =
  IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x} [first] by (REWRITE_TAC [EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN SET_TAC []), hyp;
  COUNTABLE (IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x}) [second]
  proof
    now [sufficient4]
      let f be num->A;
      assume s SUBSET IMAGE f (:num) [hyp2];
      thus (forall x. x IN s ==> (exists f. t x SUBSET IMAGE f (:num)))
      ==> COUNTABLE {x,y | x IN s /\ y IN t x}
      proof
        (exists f. forall x. x IN s ==> t x SUBSET IMAGE (f x) (:num))
        ==> COUNTABLE {x,y | x IN s /\ y IN t x} [sufficient6]
        proof
          assume exists f. forall x. x IN s ==> t x SUBSET IMAGE (f x) (:num) [given];
          consider g such that forall x. x IN s ==> t x SUBSET IMAGE (g x) (:num) [given_fact] by MESON_TAC, given;
          exists t'. COUNTABLE t' /\ {x,y | x IN s /\ y IN t x} SUBSET t' [sufficient7]
          proof
            take IMAGE (\(m,n). f m,g (f m) n) ((:num) CROSS (:num));
            forall x.
                x IN {x,y | x IN s /\ y IN t x}
                ==> x IN IMAGE (\(m,n). f m,g (f m) n) ((:num) CROSS (:num)) [sufficient9] by (REWRITE_TAC
              [IN_IMAGE;
              FORALL_PAIR_THM;
              IN_ELIM_PAIR_THM;
              EXISTS_PAIR_THM;
              IN_CROSS;
              IN_UNIV] THEN ASM SET_TAC []), hyp2, given_fact;
            {x,y | x IN s /\ y IN t x} SUBSET
            IMAGE (\(m,n). f m,g (f m) n) ((:num) CROSS (:num)) [sufficient8] by REWRITE_TAC [SUBSET; FORALL_IN_UNIONS], sufficient9;
          qed by ASM_SIMP_TAC [COUNTABLE_IMAGE; COUNTABLE_CROSS; NUM_COUNTABLE], hyp2, given_fact, sufficient8;
        qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient7;
        (forall x. exists f. x IN s ==> t x SUBSET IMAGE f (:num))
        ==> COUNTABLE {x,y | x IN s /\ y IN t x} [sufficient5] by REWRITE_TAC [SKOLEM_THM], sufficient6;
      qed by GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [RIGHT_IMP_EXISTS_THM], hyp2, sufficient5;
    end;
    (exists f. s SUBSET IMAGE f (:num)) /\
    (forall x. x IN s ==> (exists f. t x SUBSET IMAGE f (:num)))
    ==> COUNTABLE {x,y | x IN s /\ y IN t x} [sufficient3] by DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:num->A`) MP_TAC), sufficient4;
    COUNTABLE s /\ (forall x. x IN s ==> COUNTABLE (t x))
    ==> COUNTABLE {x,y | x IN s /\ y IN t x} [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV) [COUNTABLE_AS_IMAGE_SUBSET_EQ], sufficient3;
    COUNTABLE {x,y | x IN s /\ y IN t x} [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
  qed by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient;
qed by SUBGOAL_THEN
  `{(f:A->B->C) x y | x IN s /\ y IN (t x)} =
                IMAGE (\(x,y). f x y) {(x,y) | x IN s /\ y IN (t x)}`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let COUNTABLE_CARD_ADD = Miz3_inline.prove
 (`!s:A->bool t:B->bool. COUNTABLE s /\ COUNTABLE t ==> COUNTABLE(s +_c t)`,
  ("@binding:Library/card.ml:1792:4:COUNTABLE_CARD_ADD:0", {miz|!(s:A->bool) (t:B->bool). (COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s +_c t))
proof
  (!(s :A->bool).
   (!(t :B->bool).
    s <=_c (:num) /\ t <=_c (:num) ==> s +_c t <=_c (:num))) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    assume s <=_c (:num) /\ t <=_c (:num) [hyp];
    INFINITE (:num) /\ (:num) <=_c (:num) [sufficient4] by REWRITE_TAC [num_INFINITE; CARD_LE_REFL];
    (:num) +_c (:num) <=_c (:num) [sufficient3] by MATCH_MP_TAC CARD_ADD_ABSORB_LE, sufficient4;
    s +_c t <=_c (:num) +_c (:num) /\ (:num) +_c (:num) <=_c (:num) [sufficient2] by ASM_SIMP_TAC [CARD_LE_ADD], hyp, sufficient3;
  qed by TRANS_TAC CARD_LE_TRANS `(:num) +_c (:num)`, hyp, sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_CARD_ADD_EQ = Miz3_inline.prove
 (`!s:A->bool t:B->bool. COUNTABLE(s +_c t) <=> COUNTABLE s /\ COUNTABLE t`,
  ("@binding:Library/card.ml:1799:4:COUNTABLE_CARD_ADD_EQ:0", {miz|!(s:A->bool) (t:B->bool). (COUNTABLE (s +_c t) <=> COUNTABLE s /\ COUNTABLE t)
proof
  let s be A->bool;
  let t be B->bool;
  COUNTABLE (s +_c t) ==> COUNTABLE s /\ COUNTABLE t [forward]
  proof
    COUNTABLE (s +_c t) ==> COUNTABLE s [first]
    proof
      s <=_c s +_c t [sufficient] by REWRITE_TAC [CARD_LE_ADDL; CARD_LE_ADDR];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_COUNTABLE), sufficient;
    COUNTABLE (s +_c t) ==> COUNTABLE t [second]
    proof
      t <=_c s +_c t [sufficient2] by REWRITE_TAC [CARD_LE_ADDL; CARD_LE_ADDR];
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_COUNTABLE), sufficient2;
  qed by DISCH_THEN (fun th -> then_ CONJ_TAC (MP_TAC th)), first, second;
  COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s +_c t) [backward] by REWRITE_TAC [COUNTABLE_CARD_ADD];
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_CARD_MUL = Miz3_inline.prove
 (`!s:A->bool t:B->bool. COUNTABLE s /\ COUNTABLE t ==> COUNTABLE(s *_c t)`,
  ("@binding:Library/card.ml:1806:4:COUNTABLE_CARD_MUL:0", {miz|!(s:A->bool) (t:B->bool). (COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s *_c t))
proof
  let s be A->bool;
  let t be B->bool;
  assume COUNTABLE s /\ COUNTABLE t [hyp];
qed by (REWRITE_TAC [mul_c] THEN ASM_SIMP_TAC [COUNTABLE_PRODUCT_DEPENDENT]), hyp;
|miz}));;

let COUNTABLE_CARD_MUL_EQ = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        COUNTABLE(s *_c t) <=> s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t`,
  ("@binding:Library/card.ml:1811:4:COUNTABLE_CARD_MUL_EQ:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  COUNTABLE (s *_c t) =
  (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t))) [1]
proof
  let s be A->bool;
  let t be B->bool;
  t = {}
  ==> s = {}
  ==> COUNTABLE {x,y | x IN s /\ y IN t} =
      (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [2]
  proof
    assume t = {} [3];
    assume s = {} [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [COUNTABLE_EMPTY;
  EMPTY_GSPEC;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x,y | F} = {}")]),4,3;
  ~(t = {})
  ==> s = {}
  ==> COUNTABLE {x,y | x IN s /\ y IN t} =
      (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [5]
  proof
    assume ~(t = {}) [6];
    assume s = {} [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [COUNTABLE_EMPTY;
  EMPTY_GSPEC;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x,y | F} = {}")]),7,6;
  t = {}
  ==> ~(s = {})
  ==> COUNTABLE {x,y | x IN s /\ y IN t} =
      (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [8]
  proof
    assume t = {} [9];
    assume ~(s = {}) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [COUNTABLE_EMPTY;
  EMPTY_GSPEC;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x,y | F} = {}")]),10,9;
  ~(t = {})
  ==> ~(s = {})
  ==> COUNTABLE {x,y | x IN s /\ y IN t} =
      (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [11]
  proof
    assume ~(t = {}) [12];
    assume ~(s = {}) [13];
    COUNTABLE {x,y | x IN s /\ y IN t} ==> COUNTABLE s [14]
    proof
      assume COUNTABLE {x,y | x IN s /\ y IN t} [15];
      !x. x IN s ==> (?p1 p2. x = p1 /\ p1 IN s /\ p2 IN t) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),13,12,15;
      !x.
          x IN s
          ==> (?p1 p2. x = p1 /\ p1,p2 IN {x,y | x IN s /\ y IN t}) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_PAIR_THM]),13,12,15,16;
      COUNTABLE (IMAGE FST (s *_c t)) /\ s SUBSET IMAGE FST (s *_c t) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [COUNTABLE_IMAGE; mul_c; SUBSET; IN_IMAGE; EXISTS_PAIR_THM]),13,12,15,17;
      ?t. COUNTABLE t /\ s SUBSET t [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE FST ((s:A->bool) *_c (t:B->bool))")),13,12,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),13,12,15,19;
    COUNTABLE {x,y | x IN s /\ y IN t} ==> COUNTABLE t [20]
    proof
      assume COUNTABLE {x,y | x IN s /\ y IN t} [21];
      !x. x IN t ==> (?p1 p2. x = p2 /\ p1 IN s /\ p2 IN t) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),13,12,21;
      !x.
          x IN t
          ==> (?p1 p2. x = p2 /\ p1,p2 IN {x,y | x IN s /\ y IN t}) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_PAIR_THM]),13,12,21,22;
      COUNTABLE (IMAGE SND (s *_c t)) /\ t SUBSET IMAGE SND (s *_c t) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [COUNTABLE_IMAGE; mul_c; SUBSET; IN_IMAGE; EXISTS_PAIR_THM]),13,12,21,23;
      ?t'. COUNTABLE t' /\ t SUBSET t' [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE SND ((s:A->bool) *_c (t:B->bool))")),13,12,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),13,12,21,25;
    COUNTABLE {x,y | x IN s /\ y IN t} ==> COUNTABLE s /\ COUNTABLE t [26]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),13,12,14,20;
    COUNTABLE s /\ COUNTABLE t ==> COUNTABLE {x,y | x IN s /\ y IN t} [27]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [REWRITE_RULE [mul_c] COUNTABLE_CARD_MUL]),13,12;
    COUNTABLE {x,y | x IN s /\ y IN t} = (COUNTABLE s /\ COUNTABLE t) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),13,12,26,27;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [COUNTABLE_EMPTY;
  EMPTY_GSPEC;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x,y | F} = {}")]),13,12,28;
  COUNTABLE {x,y | x IN s /\ y IN t} =
  (s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [29] by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "s:A->bool = {}"; parse_term "t:B->bool = {}"]),2,5,8,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mul_c]),29;
|miz}));;

let CARD_EQ_PCROSS = Miz3_inline.prove
 (`!s:A^M->bool t:A^N->bool. s PCROSS t =_c s *_c t`,
  ("@binding:Library/card.ml:1825:4:CARD_EQ_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool). (s PCROSS t =_c s *_c t)
proof
  let s be A^M->bool;
  let t be A^N->bool;
  exists f g.
      (forall x.
           x IN s PCROSS t
           ==> f x IN {x,y | x IN s /\ y IN t} /\ g (f x) = x) /\
      (forall y.
           y IN {x,y | x IN s /\ y IN t}
           ==> g y IN s PCROSS t /\ f (g y) = y) [sufficient]
  proof
    take (\(z :A^(M,N)finite_sum). fstcart z,sndcart z);
    (forall x.
         x IN s PCROSS t
         ==> fstcart x,sndcart x IN {x,y | x IN s /\ y IN t} /\
             pastecart (fstcart x) (sndcart x) = x) /\
    (forall x y.
         x IN s /\ y IN t
         ==> (x IN s /\ y IN t) /\
             fstcart (pastecart x y),sndcart (pastecart x y) = x,y) [sufficient3] by REWRITE_TAC [IN_ELIM_PAIR_THM; PASTECART_FST_SND; FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART];
    (forall x.
         x IN s PCROSS t
         ==> (\z. fstcart z,sndcart z) x IN {x,y | x IN s /\ y IN t} /\
             (\(x,y). pastecart x y) ((\z. fstcart z,sndcart z) x) = x) /\
    (forall y.
         y IN {x,y | x IN s /\ y IN t}
         ==> (\(x,y). pastecart x y) y IN s PCROSS t /\
             (\z. fstcart z,sndcart z) ((\(x,y). pastecart x y) y) = y) [sufficient2] by REWRITE_TAC [FORALL_IN_GSPEC; PASTECART_IN_PCROSS], sufficient3;
  qed by EXISTS_TAC `\(x:A^M,y:A^N). pastecart x y`, sufficient2;
qed by REWRITE_TAC [EQ_C_BIJECTIONS; mul_c], sufficient;
|miz}));;

let COUNTABLE_PCROSS_EQ = Miz3_inline.prove
 (`!s:A^M->bool t:A^N->bool.
        COUNTABLE(s PCROSS t) <=>
        s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t`,
  ("@binding:Library/card.ml:1834:4:COUNTABLE_PCROSS_EQ:0", {miz|!(s:A^M->bool) (t:A^N->bool). (COUNTABLE (s PCROSS t) <=>
s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t)
proof
  let s be A^M->bool;
  let t be A^N->bool;
  exists y.
      (COUNTABLE (s PCROSS t) <=> y) /\
      (y <=> s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t) [sufficient]
  proof
    take COUNTABLE (s *_c t);
    thus COUNTABLE (s PCROSS t) <=> COUNTABLE (s *_c t)
    proof
      s PCROSS t =_c s *_c t [sufficient2] by REWRITE_TAC [CARD_EQ_PCROSS];
    qed by MATCH_MP_TAC CARD_COUNTABLE_CONG, sufficient2;
    thus COUNTABLE (s *_c t) <=> s = {} \/ t = {} \/ COUNTABLE s /\ COUNTABLE t by REWRITE_TAC [COUNTABLE_CARD_MUL_EQ];
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let COUNTABLE_PCROSS = Miz3_inline.prove
 (`!s:A^M->bool t:A^N->bool.
        COUNTABLE s /\ COUNTABLE t ==> COUNTABLE(s PCROSS t)`,
  ("@binding:Library/card.ml:1843:4:COUNTABLE_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool). (COUNTABLE s /\ COUNTABLE t ==> COUNTABLE (s PCROSS t)) by SIMP_TAC [COUNTABLE_PCROSS_EQ];
|miz}));;

let INT_COUNTABLE = Miz3_inline.prove
 (`COUNTABLE (:int)`,
  ("@binding:Library/card.ml:1848:4:INT_COUNTABLE:0", {miz|COUNTABLE (:int)
proof
  exists t. COUNTABLE t /\ (:int) SUBSET t [sufficient]
  proof
    take (IMAGE :(num->int)->(num->bool)->int->bool) (\n. &n) (:num) UNION
    (IMAGE :(num->int)->(num->bool)->int->bool) (\n. -- &n) (:num);
    (:int) SUBSET IMAGE (\n. &n) (:num) UNION IMAGE (\n. -- &n) (:num) [sufficient2] by (REWRITE_TAC [SUBSET; FORALL_INT_CASES] THEN SET_TAC []);
  qed by SIMP_TAC [COUNTABLE_UNION; COUNTABLE_IMAGE; NUM_COUNTABLE], sufficient2;
qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient;
|miz}));;

let CARD_EQ_INT_NUM = Miz3_inline.prove
 (`(:int) =_c (:num)`,
  ("@binding:Library/card.ml:1855:4:CARD_EQ_INT_NUM:0", {miz|(:int) =_c (:num)
proof
  exists f.
      (forall x. x IN (:num) ==> f x IN (:int)) /\
      (forall x y. x IN (:num) /\ y IN (:num) /\ f x = f y ==> x = y) [sufficient2]
  proof
    take (& :num->int);
  qed by SIMP_TAC [INT_OF_NUM_EQ; IN_UNIV];
  (:num) <=_c (:int) [sufficient] by REWRITE_TAC [le_c], sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM; GSYM COUNTABLE_ALT; INT_COUNTABLE], sufficient;
|miz}));;

let int_INFINITE = Miz3_inline.prove
 (`INFINITE (:int)`,
  ("@binding:Library/card.ml:1861:4:int_INFINITE:0", {miz|INFINITE (:int) by (SUBST1_TAC (MATCH_MP CARD_INFINITE_CONG CARD_EQ_INT_NUM) THEN REWRITE_TAC [num_INFINITE]);
|miz}));;

let COUNTABLE_CART = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= dimindex(:N) ==> COUNTABLE {x | P i x})
       ==> COUNTABLE {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)}`,
  ("@binding:Library/card.ml:1866:4:COUNTABLE_CART:0", {miz|!P. ((forall i. 1 <= i /\ i <= dimindex (:N) ==> COUNTABLE {x | P i x})
==> COUNTABLE
    {(v' :A^N) | forall i.
                     1 <= i /\ i <= dimindex (:N) ==> P i ((v' :A^N)$i)})
proof
  let P be num->A->bool;
  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> COUNTABLE {x | P i x} [hyp];
  forall n.
      n <= dimindex (:N)
      ==> COUNTABLE
          {(v' :A^N) | (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ i <= n
                            ==> P i ((v' :A^N)$i)) /\
                       (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ n < i
                            ==> (v' :A^N)$i = (@x. false))} [first]
  proof
    0 <= dimindex (:N)
    ==> COUNTABLE
        {(v' :A^N) | (forall i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= 0
                          ==> P i ((v' :A^N)$i)) /\
                     (forall i.
                          1 <= i /\ i <= dimindex (:N) /\ 0 < i
                          ==> (v' :A^N)$i = (@x. false))} [base]
    proof
      {(v' :A^N) | forall i.
                       1 <= i /\ i <= dimindex (:N)
                       ==> (v' :A^N)$i = (@x. false)} =
      {(lambda i. @x. false)} [sufficient3] by SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM; CART_EQ; LAMBDA_BETA];
      0 <= dimindex (:N)
      ==> COUNTABLE
          {(v' :A^N) | forall i.
                           1 <= i /\ i <= dimindex (:N)
                           ==> (v' :A^N)$i = (@x. false)} [sufficient2] by SUBGOAL_THEN
        `{v | !i. 1 <= i /\ i <= dimindex (:N) ==> v$i = (@x. F)} =
            {(lambda i. @x. F):A^N}`
        (fun th -> SIMP_TAC [COUNTABLE_SING; th]), hyp, sufficient3;
      0 <= dimindex (:N)
      ==> COUNTABLE
          {(v' :A^N) | forall i.
                           1 <= i /\ i <= dimindex (:N) /\ 0 < i
                           ==> (v' :A^N)$i = (@x. false)} [sufficient] by SIMP_TAC
        [ARITH_RULE
           `1 <= i /\ i <= n /\ 0 < i <=> 1 <= i /\ i <= n`], hyp, sufficient2;
    qed by REWRITE_TAC [ARITH_RULE `1 <= i /\ i <= n /\ i <= 0 <=> F`], sufficient;
    now [step]
      let n be num;
      assume n <= dimindex (:N)
      ==> COUNTABLE
          {(v' :A^N) | (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ i <= n
                            ==> P i ((v' :A^N)$i)) /\
                       (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ n < i
                            ==> (v' :A^N)$i = (@x. false))} [hyp2];
      thus SUC n <= dimindex (:N)
      ==> COUNTABLE
          {(v' :A^N) | (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                            ==> P i ((v' :A^N)$i)) /\
                       (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                            ==> (v' :A^N)$i = (@x. false))}
      proof
        assume SUC n <= dimindex (:N) [hyp3];
        (?(t :A^N->bool).
         COUNTABLE t /\
         {v' | (forall i.
                    1 <= i /\ i <= dimindex (:N) /\ i <= SUC n ==> P i (v'$i)) /\
               (forall i.
                    1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                    ==> v'$i = (@x. false))} SUBSET
         t) [sufficient4]
        proof
          take IMAGE
          (\(x,(v :A^N)). ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
          {x,v' | x IN {x | P (SUC n) x} /\
                  v' IN
                  {v' | (forall i.
                             1 <= i /\ i <= dimindex (:N) /\ i <= n
                             ==> P i (v'$i)) /\
                        (forall i.
                             1 <= i /\ i <= dimindex (:N) /\ n < i
                             ==> v'$i = (@x. false))}};
          thus (COUNTABLE :(A^N->bool)->bool)
          (IMAGE (\(x,(v :A^N)). lambda i. if i = SUC n then x else (v :A^N)$i)
          {x,v' | x IN {x | P (SUC n) x} /\
                  v' IN
                  {v' | (forall i.
                             1 <= i /\ i <= dimindex (:N) /\ i <= n
                             ==> P i (v'$i)) /\
                        (forall i.
                             1 <= i /\ i <= dimindex (:N) /\ n < i
                             ==> v'$i = (@x. false))}})
          proof
            COUNTABLE
            {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                           (v' :A^N) IN
                           {(v' :A^N) | (forall i.
                                             1 <= i /\ i <= dimindex (:N) /\ i <= n
                                             ==> P i ((v' :A^N)$i)) /\
                                        (forall i.
                                             1 <= i /\ i <= dimindex (:N) /\ n < i
                                             ==> (v' :A^N)$i = (@x. false))}} [sufficient9] by ASM_SIMP_TAC
              [REWRITE_RULE [CROSS] COUNTABLE_CROSS;
              ARITH_RULE `1 <= SUC n`;
              ARITH_RULE `SUC n <= m ==> n <= m`], hyp, hyp2, hyp3;
          qed by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient9;
          thus {(v' :A^N) | (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                            ==> P i ((v' :A^N)$i)) /\
                       (forall i.
                            1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                            ==> (v' :A^N)$i = (@x. false))} SUBSET
          IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
          {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                         (v' :A^N) IN
                         {(v' :A^N) | (forall i.
                                           1 <= i /\ i <= dimindex (:N) /\ i <= n
                                           ==> P i ((v' :A^N)$i)) /\
                                      (forall i.
                                           1 <= i /\ i <= dimindex (:N) /\ n < i
                                           ==> (v' :A^N)$i = (@x. false))}}
          proof
            now [sufficient6]
              let v be A^N;
              thus v IN
              {(v' :A^N) | (forall i.
                                1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                                ==> P i ((v' :A^N)$i)) /\
                           (forall i.
                                1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                                ==> (v' :A^N)$i = (@x. false))}
              ==> (exists p1 p2.
                       v = (lambda i. if i = SUC n then p1 else p2$i) /\
                       p1 IN {x | P (SUC n) x} /\
                       p2 IN
                       {(v' :A^N) | (forall i.
                                         1 <= i /\ i <= dimindex (:N) /\ i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (forall i.
                                         1 <= i /\ i <= dimindex (:N) /\ n < i
                                         ==> (v' :A^N)$i = (@x. false))})
              proof
                (forall i. 1 <= i /\ i <= dimindex (:N) /\ i <= SUC n ==> P i (v$i)) /\
                (forall i.
                     1 <= i /\ i <= dimindex (:N) /\ SUC n < i ==> v$i = (@x. false))
                ==> (exists p1 (p2 :A^N).
                         v = (lambda i. if i = SUC n then p1 else (p2 :A^N)$i) /\
                         P (SUC n) p1 /\
                         (forall i.
                              1 <= i /\ i <= dimindex (:N) /\ i <= n
                              ==> P i ((p2 :A^N)$i)) /\
                         (forall i.
                              1 <= i /\ i <= dimindex (:N) /\ n < i
                              ==> (p2 :A^N)$i = (@x. false))) [sufficient7]
                proof
                  assume (forall i. 1 <= i /\ i <= dimindex (:N) /\ i <= SUC n ==> P i (v$i)) /\
                  (forall i.
                       1 <= i /\ i <= dimindex (:N) /\ SUC n < i ==> v$i = (@x. false)) [hyp4];
                  take v$SUC n;
                  take ((lambda i. if i = SUC n then @x. false else v$i) :A^N);
                  (forall i.
                       1 <= i /\ i <= dimindex (:N)
                       ==> v$i = (if i = SUC n then v$SUC n else v$i)) /\
                  P (SUC n) (v$SUC n) /\
                  (forall i. 1 <= i /\ i <= dimindex (:N) /\ i <= n ==> P i (v$i)) /\
                  (forall i.
                       1 <= i /\ i <= dimindex (:N) /\ n < i
                       ==> (if i = SUC n then @x. false else v$i) = (@x. false)) [sufficient8] by ASM_MESON_TAC
                    [LE;
                    ARITH_RULE `1 <= SUC n`;
                    ARITH_RULE `n < i /\ ~(i = SUC n) ==> SUC n < i`], hyp, hyp2, hyp3, hyp4;
                qed by SIMP_TAC
                  [CART_EQ; LAMBDA_BETA; ARITH_RULE `i <= n ==> ~(i = SUC n)`], hyp, hyp2, hyp3, hyp4, sufficient8;
              qed by REWRITE_TAC [IN_ELIM_THM], sufficient7;
            end;
            forall x.
                x IN
                {(v' :A^N) | (forall i.
                                  1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                                  ==> P i ((v' :A^N)$i)) /\
                             (forall i.
                                  1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                                  ==> (v' :A^N)$i = (@x. false))}
                ==> (exists p1 p2.
                         x = (lambda i. if i = SUC n then p1 else p2$i) /\
                         p1 IN {x | P (SUC n) x} /\
                         p2 IN
                         {(v' :A^N) | (forall i.
                                           1 <= i /\ i <= dimindex (:N) /\ i <= n
                                           ==> P i ((v' :A^N)$i)) /\
                                      (forall i.
                                           1 <= i /\ i <= dimindex (:N) /\ n < i
                                           ==> (v' :A^N)$i = (@x. false))}) [sufficient5] by X_GEN_TAC `v:A^N`, hyp, hyp2, hyp3, sufficient6;
          qed by REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM], sufficient5;
        end;
      qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient4;
    end;
  qed by INDUCT_TAC, base, step;
  (dimindex (:N) <= dimindex (:N)
   ==> COUNTABLE
       {(v' :A^N) | (forall i.
                         1 <= i /\
                         i <= dimindex (:N) /\
                         i <= dimindex (:N)
                         ==> P i ((v' :A^N)$i)) /\
                    (forall i.
                         1 <= i /\
                         i <= dimindex (:N) /\
                         dimindex (:N) < i
                         ==> (v' :A^N)$i = (@x. false))})
  ==> COUNTABLE
      {(v' :A^N) | forall i.
                       1 <= i /\ i <= dimindex (:N) ==> P i ((v' :A^N)$i)} [second] by REWRITE_TAC [LE_REFL; LET_ANTISYM];
qed by SUBGOAL_THEN
  `!n. n <= dimindex(:N)
        ==> COUNTABLE {v:A^N | (!i. 1 <= i /\ i <= dimindex(:N) /\ i <= n
                                 ==> P i (v$i)) /\
                            (!i. 1 <= i /\ i <= dimindex(:N) /\ n < i
                                 ==> v$i = @x. F)}`
  ((o) MP_TAC (SPEC `dimindex(:N)`)), hyp, first, second;
|miz}));;

let EXISTS_COUNTABLE_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P f s.
    (?t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. COUNTABLE t /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ("@binding:Library/card.ml:1907:4:EXISTS_COUNTABLE_SUBSET_IMAGE_INJ:0", {miz|!P (f:?161951->?161958) s. ((exists t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t.
     COUNTABLE t /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
     P (IMAGE f t)))
proof
  forall P (f :?161951->?161958) s.
      (exists t.
           t SUBSET IMAGE (f :?161951->?161958) s /\ COUNTABLE t /\ P t) <=>
      (exists t.
           t SUBSET s /\
           COUNTABLE t /\
           (forall x y.
                x IN t /\ y IN t
                ==> ((f :?161951->?161958) x = (f :?161951->?161958) y <=>
                     x = y)) /\
           P (IMAGE (f :?161951->?161958) t)) [sufficient]
  proof
    let P be (?161958->bool)->bool;
    let f be ?161951->?161958;
    let s be ?161951->bool;
    now [sufficient4]
      let t be ?161951->bool;
      thus t SUBSET s /\
      (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
      COUNTABLE (IMAGE f t) /\
      P (IMAGE f t) <=>
      t SUBSET s /\
      COUNTABLE t /\
      (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
      P (IMAGE f t) by MESON_TAC [COUNTABLE_IMAGE_INJ_EQ];
    end;
    (\t.
         t SUBSET s /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         COUNTABLE (IMAGE f t) /\
         P (IMAGE f t)) =
    (\t.
         t SUBSET s /\
         COUNTABLE t /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t)) [sufficient3] by ABS_TAC, sufficient4;
    (exists t.
         t SUBSET s /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         COUNTABLE (IMAGE f t) /\
         P (IMAGE f t)) <=>
    (exists t.
         t SUBSET s /\
         COUNTABLE t /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t)) [sufficient2] by AP_TERM_TAC, sufficient3;
  qed by REWRITE_TAC [EXISTS_SUBSET_IMAGE_INJ], sufficient2;
qed by ONCE_REWRITE_TAC [TAUT `p /\ q /\ r <=> q /\ p /\ r`], sufficient;
|miz}));;

let FORALL_COUNTABLE_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P f s. (!t. COUNTABLE t /\ t SUBSET IMAGE f s ==> P t) <=>
           (!t. COUNTABLE t /\ t SUBSET s /\
                (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
                 ==> P(IMAGE f t))`,
  ("@binding:Library/card.ml:1917:4:FORALL_COUNTABLE_SUBSET_IMAGE_INJ:0", {miz|!P (f:?162047->?162054) s. ((forall t. COUNTABLE t /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t.
     COUNTABLE t /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
     ==> P (IMAGE f t)))
proof
  let P be (?162054->bool)->bool;
  let f be ?162047->?162054;
  let s be ?162047->bool;
  ~(exists t. ~(COUNTABLE t /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t.
        ~(COUNTABLE t /\
          t SUBSET s /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
          ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; EXISTS_COUNTABLE_SUBSET_IMAGE_INJ; GSYM CONJ_ASSOC];
qed by ONCE_REWRITE_TAC [MESON [] `(!t. p t) <=> ~(?t. ~p t)`], sufficient;
|miz}));;

let EXISTS_COUNTABLE_SUBSET_IMAGE = Miz3_inline.prove
 (`!P f s.
    (?t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. COUNTABLE t /\ t SUBSET s /\ P (IMAGE f t))`,
  ("@binding:Library/card.ml:1926:4:EXISTS_COUNTABLE_SUBSET_IMAGE:0", {miz|!P (f:?162085->?162105) s. ((exists t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t. COUNTABLE t /\ t SUBSET s /\ P (IMAGE f t)))
proof
  let P be (?162105->bool)->bool;
  let f be ?162085->?162105;
  let s be ?162085->bool;
  (exists t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t)
  ==> (exists t. COUNTABLE t /\ t SUBSET s /\ P (IMAGE f t)) [forward] by (REWRITE_TAC [EXISTS_COUNTABLE_SUBSET_IMAGE_INJ] THEN MESON_TAC []);
  (exists t. COUNTABLE t /\ t SUBSET s /\ P (IMAGE f t))
  ==> (exists t. COUNTABLE t /\ t SUBSET IMAGE f s /\ P t) [backward] by MESON_TAC [COUNTABLE_IMAGE; IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let FORALL_COUNTABLE_SUBSET_IMAGE = Miz3_inline.prove
 (`!P f s. (!t. COUNTABLE t /\ t SUBSET IMAGE f s ==> P t) <=>
           (!t. COUNTABLE t /\ t SUBSET s ==> P(IMAGE f t))`,
  ("@binding:Library/card.ml:1934:4:FORALL_COUNTABLE_SUBSET_IMAGE:0", {miz|!P (f:?162151->?162171) s. ((forall t. COUNTABLE t /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t. COUNTABLE t /\ t SUBSET s ==> P (IMAGE f t)))
proof
  let P be (?162171->bool)->bool;
  let f be ?162151->?162171;
  let s be ?162151->bool;
  ~(exists t. ~(COUNTABLE t /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t. ~(COUNTABLE t /\ t SUBSET s ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC; EXISTS_COUNTABLE_SUBSET_IMAGE];
qed by ONCE_REWRITE_TAC [MESON [] `(!x. P x) <=> ~(?x. ~P x)`], sufficient;
|miz}));;

let COUNTABLE_SUBSET_IMAGE = Miz3_inline.prove
 (`!f:A->B s t.
        COUNTABLE(t) /\ t SUBSET (IMAGE f s) <=>
        ?s'. COUNTABLE s' /\ s' SUBSET s /\ (t = IMAGE f s')`,
  ("@binding:Library/card.ml:1941:4:COUNTABLE_SUBSET_IMAGE:0", {miz|!(f:A->B) s t. (COUNTABLE t /\ t SUBSET IMAGE f s <=>
(exists s'. COUNTABLE s' /\ s' SUBSET s /\ t = IMAGE f s'))
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  COUNTABLE t /\ t SUBSET IMAGE f s
  ==> (exists s'. COUNTABLE s' /\ s' SUBSET s /\ t = IMAGE f s') [forward]
  proof
    forall t.
        COUNTABLE t /\ t SUBSET IMAGE f s
        ==> (exists s'. COUNTABLE s' /\ s' SUBSET s /\ t = IMAGE f s') [sufficient] by (REWRITE_TAC [FORALL_COUNTABLE_SUBSET_IMAGE] THEN MESON_TAC []);
  qed by SPEC_TAC (`t:B->bool`, `t:B->bool`), sufficient;
  (exists s'. COUNTABLE s' /\ s' SUBSET s /\ t = IMAGE f s')
  ==> COUNTABLE t /\ t SUBSET IMAGE f s [backward] by ASM_MESON_TAC [COUNTABLE_IMAGE; IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_IMAGE_EQ = Miz3_inline.prove
 (`!(f:A->B) s. COUNTABLE(IMAGE f s) <=>
                ?t. COUNTABLE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t`,
  ("@binding:Library/card.ml:1950:4:COUNTABLE_IMAGE_EQ:0", {miz|!(f:A->B) s. (COUNTABLE (IMAGE f s) <=>
(exists t. COUNTABLE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t)) by MESON_TAC [COUNTABLE_SUBSET_IMAGE; COUNTABLE_IMAGE; SUBSET_REFL];
|miz}));;

let COUNTABLE_IMAGE_EQ_INJ = Miz3_inline.prove
 (`!(f:A->B) s. COUNTABLE(IMAGE f s) <=>
                ?t. COUNTABLE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t /\
                    (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))`,
  ("@binding:Library/card.ml:1955:4:COUNTABLE_IMAGE_EQ_INJ:0", {miz|!(f:A->B) s. (COUNTABLE (IMAGE f s) <=>
(exists t.
     COUNTABLE t /\
     t SUBSET s /\
     IMAGE f s = IMAGE f t /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))))
proof
  let f be A->B;
  let s be A->bool;
  COUNTABLE (IMAGE f s)
  ==> (exists t.
           COUNTABLE t /\
           t SUBSET s /\
           IMAGE f s = IMAGE f t /\
           (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) [forward]
  proof
    assume COUNTABLE (IMAGE f s) [hyp];
    forall u.
        u SUBSET s /\
        (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
        IMAGE f s = IMAGE f u
        ==> COUNTABLE u /\
            u SUBSET s /\
            IMAGE f s = IMAGE f u /\
            (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) [sufficient3] by ASM_METIS_TAC [COUNTABLE_IMAGE_INJ_EQ], hyp;
    (exists u.
         u SUBSET s /\
         (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
         IMAGE f s = IMAGE f u)
    ==> (exists t.
             COUNTABLE t /\
             t SUBSET s /\
             IMAGE f s = IMAGE f t /\
             (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
    (IMAGE f s SUBSET IMAGE f s <=>
     (exists u.
          u SUBSET s /\
          (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
          IMAGE f s = IMAGE f u))
    ==> (exists t.
             COUNTABLE t /\
             t SUBSET s /\
             IMAGE f s = IMAGE f t /\
             (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) [sufficient] by REWRITE_TAC [SUBSET_REFL], sufficient2;
  qed by MP_TAC
    (ISPECL
       [`f:A->B`;
       `IMAGE (f:A->B) s`;
       `s:A->bool`] SUBSET_IMAGE_INJ), hyp, sufficient;
  (exists t.
       COUNTABLE t /\
       t SUBSET s /\
       IMAGE f s = IMAGE f t /\
       (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)))
  ==> COUNTABLE (IMAGE f s) [backward] by MESON_TAC [COUNTABLE_IMAGE];
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_FLD = Miz3_inline.prove
 (`!l:A->A->bool. COUNTABLE(fld l) <=> COUNTABLE {(x,y) | l x y}`,
  ("@binding:Library/card.ml:1966:4:COUNTABLE_FLD:0", {miz|!(l:A->A->bool). (COUNTABLE (fld l) <=> COUNTABLE {x,y | l x y})
proof
  let l be A->A->bool;
  COUNTABLE (fld l) ==> COUNTABLE {x,y | l x y} [forward]
  proof
    forall p1 p2.
        l p1 p2
        ==> (exists y. l p1 y \/ l y p1) /\ (exists y. l p2 y \/ l y p2) [sufficient4] by SET_TAC [];
    forall p1 p2. l p1 p2 ==> p1,p2 IN fld l CROSS fld l [sufficient3] by REWRITE_TAC [IN_CROSS; fld; IN_IMAGE; IN_ELIM_THM; IN_UNION], sufficient4;
    {x,y | l x y} SUBSET fld l CROSS fld l [sufficient2] by REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient3;
    COUNTABLE (fld l CROSS fld l) ==> COUNTABLE {x,y | l x y} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient2;
  qed by DISCH_THEN ((o) ((o) MP_TAC (MATCH_MP COUNTABLE_CROSS)) (W CONJ)), sufficient;
  COUNTABLE {x,y | l x y} ==> COUNTABLE (fld l) [backward]
  proof
    forall x.
        (exists y. l x y \/ l y x)
        ==> (exists x'. x = SND x' /\ (exists x y. l x y /\ x' = x,y)) \/
            (exists x'. x = FST x' /\ (exists x y. l x y /\ x' = x,y)) [sufficient9] by (REWRITE_TAC [EXISTS_PAIR_THM; PAIR_EQ] THEN SET_TAC []);
    forall x.
        x IN fld l
        ==> x IN IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y} [sufficient8] by REWRITE_TAC [IN_CROSS; fld; IN_IMAGE; IN_ELIM_THM; IN_UNION], sufficient9;
    fld l SUBSET IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y} [sufficient7] by REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient8;
    COUNTABLE (IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y})
    ==> COUNTABLE (fld l) [sufficient6] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient7;
    COUNTABLE (IMAGE SND {x,y | l x y})
    ==> COUNTABLE (IMAGE FST {x,y | l x y})
    ==> COUNTABLE (fld l) [sufficient5] by REWRITE_TAC [IMP_IMP; GSYM COUNTABLE_UNION], sufficient6;
  qed by DISCH_THEN
    ((o)
       (fun th ->
          then_ (MP_TAC (ISPEC `FST:A#A->A` th))
            (MP_TAC (ISPEC `SND:A#A->A` th)))
       (MATCH_MP COUNTABLE_IMAGE)), sufficient5;
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_UNION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (COUNTABLE UNION_OF P) {}`,
  ("@binding:Library/card.ml:1979:4:COUNTABLE_UNION_OF_EMPTY:0", {miz|!(P:(A->bool)->bool). ((COUNTABLE UNION_OF P) {}) by SIMP_TAC [UNION_OF_EMPTY; COUNTABLE_EMPTY];
|miz}));;

let COUNTABLE_INTERSECTION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (COUNTABLE INTERSECTION_OF P) UNIV`,
  ("@binding:Library/card.ml:1983:4:COUNTABLE_INTERSECTION_OF_EMPTY:0", {miz|!P. ((COUNTABLE INTERSECTION_OF P) (:A)) by SIMP_TAC [INTERSECTION_OF_EMPTY; COUNTABLE_EMPTY];
|miz}));;

let COUNTABLE_UNION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (COUNTABLE UNION_OF P) s`,
  ("@binding:Library/card.ml:1987:4:COUNTABLE_UNION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (COUNTABLE UNION_OF P) s) by SIMP_TAC [UNION_OF_INC; COUNTABLE_SING];
|miz}));;

let COUNTABLE_INTERSECTION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (COUNTABLE INTERSECTION_OF P) s`,
  ("@binding:Library/card.ml:1991:4:COUNTABLE_INTERSECTION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (COUNTABLE INTERSECTION_OF P) s) by SIMP_TAC [INTERSECTION_OF_INC; COUNTABLE_SING];
|miz}));;

let COUNTABLE_UNION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (COUNTABLE UNION_OF P) s <=>
         (COUNTABLE INTERSECTION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:Library/card.ml:1995:4:COUNTABLE_UNION_OF_COMPLEMENT:0", {miz|!P s. ((COUNTABLE UNION_OF P) s <=>
(COUNTABLE INTERSECTION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s))
proof
  let P be (A->bool)->bool;
  let s be A->bool;
  (exists u. COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
  ==> (exists u.
           COUNTABLE u /\
           (forall c. c IN u ==> P ((:A) DIFF c)) /\
           INTERS u = (:A) DIFF s) [forward]
  proof
    now [sufficient2]
      let u be (A->bool)->bool;
      assume COUNTABLE u [hyp];
      assume forall c. c IN u ==> P c [hyp2];
      assume UNIONS u = s [hyp3];
      thus exists u.
          COUNTABLE u /\
          (forall c. c IN u ==> P ((:A) DIFF c)) /\
          INTERS u = (:A) DIFF s
      proof
        take IMAGE (\c. (:A) DIFF c) u;
        (:A) DIFF UNIONS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} =
        (:A) DIFF s [sufficient4] by (REWRITE_TAC
          [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp, hyp2, hyp3;
        INTERS (IMAGE (\c. (:A) DIFF c) u) = (:A) DIFF s [sufficient3] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient4;
      qed by ASM_SIMP_TAC [COUNTABLE_IMAGE; FORALL_IN_IMAGE; COMPL_COMPL], hyp, hyp2, hyp3, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient2;
  (exists u.
       COUNTABLE u /\
       (forall c. c IN u ==> P ((:A) DIFF c)) /\
       INTERS u = (:A) DIFF s)
  ==> (exists u.
           COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [backward]
  proof
    now [sufficient5]
      let u be (A->bool)->bool;
      assume COUNTABLE u [hyp4];
      assume forall c. c IN u ==> P ((:A) DIFF c) [hyp5];
      assume INTERS u = (:A) DIFF s [hyp6];
      thus exists u. COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s
      proof
        take IMAGE (\c. (:A) DIFF c) u;
        (:A) DIFF INTERS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} = s [sufficient7] by (REWRITE_TAC
          [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp4, hyp5, hyp6;
        UNIONS (IMAGE (\c. (:A) DIFF c) u) = s [sufficient6] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient7;
      qed by ASM_SIMP_TAC [COUNTABLE_IMAGE; FORALL_IN_IMAGE; COMPL_COMPL], hyp4, hyp5, hyp6, sufficient6;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient5;
  (exists u. COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) <=>
  (exists u.
       COUNTABLE u /\
       (forall c. c IN u ==> P ((:A) DIFF c)) /\
       INTERS u = (:A) DIFF s) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [UNION_OF; INTERSECTION_OF], sufficient;
|miz}));;

let COUNTABLE_INTERSECTION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (COUNTABLE INTERSECTION_OF P) s <=>
         (COUNTABLE UNION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:Library/card.ml:2007:4:COUNTABLE_INTERSECTION_OF_COMPLEMENT:0", {miz|!P s. ((COUNTABLE INTERSECTION_OF P) s <=>
(COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s)) by REWRITE_TAC [COUNTABLE_UNION_OF_COMPLEMENT; ETA_AX; COMPL_COMPL];
|miz}));;

let COUNTABLE_UNION_OF_EXPLICIT = Miz3_inline.prove
 (`!P s:A->bool.
        P {}
        ==> ((COUNTABLE UNION_OF P) s <=>
             ?t. (!n. P(t n)) /\ UNIONS {t n | n IN (:num)} = s)`,
  ("@binding:Library/card.ml:2013:4:COUNTABLE_UNION_OF_EXPLICIT:0", {miz|(!(P :(A->bool)->bool).
 !s.
     P {}
     ==> (COUNTABLE UNION_OF P) s =
         (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s)) [1]
proof
  let P be (A->bool)->bool;
  let s be A->bool;
  assume P {} [2];
  !u.
      COUNTABLE u /\ (!c. c IN u ==> P c) /\ UNIONS u = s
      ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [3]
  proof
    let u be (A->bool)->bool;
    u = {}
    ==> COUNTABLE u /\ (!c. c IN u ==> P c) /\ UNIONS u = s
    ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [4]
    proof
      assume u = {} [5];
      (!(n :num). P ((\(n :num). ({} :A->bool)) n)) /\
      UNIONS {(\(n :num). ({} :A->bool)) (n :num) | (n :num) IN (:num)} =
      ({} :A->bool) [6]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [UNIONS_GSPEC; NOT_IN_EMPTY; EMPTY_GSPEC])),2,5;
      ?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = {} [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(\\n. {}):num->A->bool")),2,5,6;
      COUNTABLE ({} :(A->bool)->bool) /\
      (!c. c IN ({} :(A->bool)->bool) ==> P c) /\
      {} = s
      ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) ((o) SUBST1_TAC SYM) last) CONJUNCTS)),2,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [UNIONS_0]),2,5,8;
    ~(u = {})
    ==> COUNTABLE u /\ (!c. c IN u ==> P c) /\ UNIONS u = s
    ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [9]
    proof
      assume ~(u = {}) [10];
      UNIONS u = s
      ==> (!c. c IN u ==> P c)
      ==> COUNTABLE u
      ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [11]
      proof
        assume UNIONS u = s [12];
        assume !c. c IN u ==> P c [13];
        assume COUNTABLE u [14];
        !f.
            u = IMAGE f (:num)
            ==> (!n. P (f n)) /\ UNIONS {f n | n IN (:num)} = s [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),2,10,14,13,12;
        (?f. u = IMAGE f (:num))
        ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,10,14,13,12,15;
        (COUNTABLE u /\ ~(u = {}) ==> (?f. u = IMAGE f (:num)))
        ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,10,14,13,12,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "u:(A->bool)->bool") COUNTABLE_AS_IMAGE)),2,10,14,13,12,17;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "u:(A->bool)->bool = {}")),2,4,9;
  (COUNTABLE UNION_OF P) s
  ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [18]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM]),2,3;
  !t.
      (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s
      ==> (?u. COUNTABLE u /\ (!c. c IN u ==> P c) /\ UNIONS u = s) [19]
  proof
    let t be num->A->bool;
    UNIONS {t n | n IN (:num)} = s
    ==> (!n. P (t n))
    ==> (?u. COUNTABLE u /\ (!c. c IN u ==> P c) /\ UNIONS u = s) [20]
    proof
      assume UNIONS {t n | n IN (:num)} = s [21];
      assume !n. P (t n) [22];
      COUNTABLE {t n | n IN (:num)} [23]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [SIMPLE_IMAGE; COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM]),2,22,21;
      COUNTABLE {t n | n IN (:num)} /\
      (!c. c IN {t n | n IN (:num)} ==> P c) /\
      UNIONS {t n | n IN (:num)} = s [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FORALL_IN_GSPEC]),2,22,21,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{t n:A->bool | n IN (:num)}")),2,22,21,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,20;
  (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s)
  ==> (COUNTABLE UNION_OF P) s [25]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM]),2,19;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,18,25;
|miz}));;

let COUNTABLE_UNION_OF_ASCENDING = Miz3_inline.prove
 (`!P s:A->bool.
        P {} /\ (!t u. P t /\ P u ==> P(t UNION u))
        ==> ((COUNTABLE UNION_OF P) s <=>
             ?t. (!n. P(t n)) /\
                 (!n. t n SUBSET t(SUC n)) /\
                 UNIONS {t n | n IN (:num)} = s)`,
  ("@binding:Library/card.ml:2034:4:COUNTABLE_UNION_OF_ASCENDING:0", {miz|(!(P :(A->bool)->bool).
 !s.
     P {} /\ (!t u. P t /\ P u ==> P (t UNION u))
     ==> (COUNTABLE UNION_OF P) s =
         (?t.
              (!n. P (t n)) /\
              (!n. t n SUBSET t (SUC n)) /\
              UNIONS {t n | n IN (:num)} = s)) [1]
proof
  (!(P :(A->bool)->bool).
   !s.
       (!t u. P t /\ P u ==> P (t UNION u))
       ==> P {}
       ==> (COUNTABLE UNION_OF P) s =
           (?t.
                (!n. P (t n)) /\
                (!n. t n SUBSET t (SUC n)) /\
                UNIONS {t n | n IN (:num)} = s)) [2]
  proof
    let P be (A->bool)->bool;
    let s be A->bool;
    assume !t u. P t /\ P u ==> P (t UNION u) [3];
    assume P {} [4];
    !t.
    UNIONS {t n | n IN (:num)} = s
    ==> (!n. P (t n))
    ==> (?t.
       (!n. P (t n)) /\
       (!n. t n SUBSET t (SUC n)) /\
       UNIONS {t n | n IN (:num)} = s) [5]
    proof
      let t be num->A->bool;
      assume UNIONS {t n | n IN (:num)} = s [6];
      assume !n. P (t n) [7];
      UNIONS {t n | n | T} = s
      ==> (!n. P ((\n. UNIONS {t m | m <= n}) n)) /\
          (!n.
               (\n. UNIONS {t m | m <= n}) n SUBSET
               (\n. UNIONS {t m | m <= n}) (SUC n)) /\
          UNIONS {(\n. UNIONS {t m | m <= n}) n | n IN (:num)} = s [8]
      proof
        assume UNIONS {t n | n | T} = s [9];
        P (UNIONS {t 0}) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [UNIONS_1]),4,3,7,9;
        P (UNIONS {t m | m = 0}) [11] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "{f x | P x \\/ Q x} = {f x | P x} UNION {f x | Q x}");
  SET_RULE (parse_term "{f x | x = a} = {f a}");
  UNIONS_UNION]),4,3,7,9,10;
        P (UNIONS {t m | m <= 0}) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE]),4,3,7,9,11;
        !n. P (UNIONS {t m | m <= n}) ==> P (UNIONS {t m | m <= SUC n}) [13]
        proof
          let n be num;
          assume P (UNIONS {t m | m <= n}) [14];
          P (UNIONS {t (SUC n)} UNION UNIONS {t m | m <= n}) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [UNIONS_1]),4,3,7,9,14;
          P (UNIONS {t m | m = SUC n \/ m <= n}) [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "{f x | P x \\/ Q x} = {f x | P x} UNION {f x | Q x}");
  SET_RULE (parse_term "{f x | x = a} = {f a}");
  UNIONS_UNION]),4,3,7,9,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE]),4,3,7,9,14,16;
        !n. P (UNIONS {t m | m <= n}) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,3,7,9,12,13;
        !n.
            {a | ?m. m <= n /\ a IN t m} SUBSET
            {a | ?m. (m = SUC n \/ m <= n) /\ a IN t m} [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),4,3,7,9;
        !n. UNIONS {t m | m <= n} SUBSET UNIONS {t m | m <= SUC n} [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; LE]),4,3,7,9,18;
        !x. (?n m. m <= n /\ x IN t m) = (?n. x IN t n) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [LE_REFL]),4,3,7;
        !x.
            (x IN {a | ?n m. m <= n /\ a IN t m}) =
            (x IN {a | ?n. a IN t n}) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV]),4,3,7,20;
        {a | ?n m. m <= n /\ a IN t m} = {a | ?n. a IN t n} [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),4,3,7,21;
        UNIONS {UNIONS {t m | m <= n} | n IN (:num)} =
        UNIONS {t n | n | T} [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]),4,3,7,22;
        UNIONS {UNIONS {t m | m <= n} | n IN (:num)} = s [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ((o) ((o) SUBST1_TAC SYM) last) CONJUNCTS)),4,3,7,9,23;
        (!n. P (UNIONS {t m | m <= n})) /\
        (!n. UNIONS {t m | m <= n} SUBSET UNIONS {t m | m <= SUC n}) /\
        UNIONS {UNIONS {t m | m <= n} | n IN (:num)} = s [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,7,9,17,19,24;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,9,25;
      (!n. P ((\n. UNIONS {t m | m <= n}) n)) /\
      (!n.
           (\n. UNIONS {t m | m <= n}) n SUBSET
           (\n. UNIONS {t m | m <= n}) (SUC n)) /\
      UNIONS {(\n. UNIONS {t m | m <= n}) n | n IN (:num)} = s [26]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FORALL_IN_IMAGE; IN_UNIV]))),4,3,7,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(\\n. UNIONS {t m | m <= n}):num->A->bool")),4,3,7,6,26;
    (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s)
    ==> (?t.
    (!n. P (t n)) /\
    (!n. t n SUBSET t (SUC n)) /\
    UNIONS {t n | n IN (:num)} = s) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->A->bool") STRIP_ASSUME_TAC)),4,3,5;
    (?t.
    (!n. P (t n)) /\
    (!n. t n SUBSET t (SUC n)) /\
    UNIONS {t n | n IN (:num)} = s)
    ==> (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) [28]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    (?t. (!n. P (t n)) /\ UNIONS {t n | n IN (:num)} = s) =
    (?t.
    (!n. P (t n)) /\
    (!n. t n SUBSET t (SUC n)) /\
    UNIONS {t n | n IN (:num)} = s) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,27,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [COUNTABLE_UNION_OF_EXPLICIT]),4,3,29;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let COUNTABLE_UNION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        COUNTABLE UNION_OF COUNTABLE UNION_OF P = COUNTABLE UNION_OF P`,
  ("@binding:Library/card.ml:2058:4:COUNTABLE_UNION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (COUNTABLE UNION_OF COUNTABLE UNION_OF P = COUNTABLE UNION_OF P)
proof
  let P be (A->bool)->bool;
  now [sufficient2]
    let s be A->bool;
    thus (COUNTABLE UNION_OF COUNTABLE UNION_OF P) s <=>
    (COUNTABLE UNION_OF P) s
    proof
      (COUNTABLE UNION_OF COUNTABLE UNION_OF P) s
      ==> (COUNTABLE UNION_OF P) s [forward]
      proof
        forall u.
            COUNTABLE u /\
            (forall c.
                 c IN u
                 ==> (exists u.
                          COUNTABLE u /\
                          (forall c. c IN u ==> P c) /\
                          UNIONS u = c)) /\
            UNIONS u = s
            ==> (exists u.
                     COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [sufficient3]
        proof
          let u be (A->bool)->bool;
          now [sufficient4]
            assume COUNTABLE u [hyp];
            thus (forall c.
                 c IN u
                 ==> (exists u.
                          COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c)) /\
            UNIONS u = s
            ==> (exists u.
                     COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
            proof
              now [sufficient8]
                let f be (A->bool)->(A->bool)->bool;
                thus (forall c.
                     c IN u
                     ==> COUNTABLE (f c) /\
                         (forall c'. c' IN f c ==> P c') /\
                         UNIONS (f c) = c)
                ==> (exists u'.
                         COUNTABLE u' /\
                         (forall c. c IN u' ==> P c) /\
                         UNIONS u' = UNIONS u)
                proof
                  assume forall c.
                      c IN u
                      ==> COUNTABLE (f c) /\
                          (forall c'. c' IN f c ==> P c') /\
                          UNIONS (f c) = c [hyp2];
                  take IMAGE SND {s,t | s IN u /\ t IN f s};
                  (forall s t. s IN u /\ t IN f s ==> P t) /\
                  UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient10]
                  proof
                    thus forall s t. s IN u /\ t IN f s ==> P t by ASM SET_TAC [], hyp, hyp2;
                    thus UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u
                    proof
                      {y | exists x. x IN {s,t | s IN u /\ t IN f s} /\ y IN SND x} =
                      UNIONS u [sufficient11] by (REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC []), hyp, hyp2;
                    qed by REWRITE_TAC [UNIONS_IMAGE], sufficient11;
                  end;
                  (forall c. c IN IMAGE SND {s,t | s IN u /\ t IN f s} ==> P c) /\
                  UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient9] by REWRITE_TAC [FORALL_IN_IMAGE; FORALL_IN_GSPEC], sufficient10;
                qed by ASM_SIMP_TAC [COUNTABLE_IMAGE; COUNTABLE_PRODUCT_DEPENDENT], hyp, hyp2, sufficient9;
              end;
              forall u'.
                  (forall c.
                       c IN u
                       ==> COUNTABLE (u' c) /\
                           (forall c'. c' IN u' c ==> P c') /\
                           UNIONS (u' c) = c)
                  ==> (exists u'.
                           COUNTABLE u' /\
                           (forall c. c IN u' ==> P c) /\
                           UNIONS u' = UNIONS u) [sufficient7] by X_GEN_TAC `f:(A->bool)->(A->bool)->bool`, hyp, sufficient8;
              (forall c.
                   exists u'.
                       c IN u
                       ==> COUNTABLE u' /\
                           (forall c. c IN u' ==> P c) /\
                           UNIONS u' = c)
              ==> (exists u'.
                       COUNTABLE u' /\
                       (forall c. c IN u' ==> P c) /\
                       UNIONS u' = UNIONS u) [sufficient6] by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient7;
              (forall c.
                   c IN u
                   ==> (exists u.
                            COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c))
              ==> (exists u'.
                       COUNTABLE u' /\
                       (forall c. c IN u' ==> P c) /\
                       UNIONS u' = UNIONS u) [sufficient5] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM], hyp, sufficient6;
            qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) SUBST1_TAC SYM)), hyp, sufficient5;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient4;
      qed by REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM], sufficient3;
      (COUNTABLE UNION_OF P) s
      ==> (COUNTABLE UNION_OF COUNTABLE UNION_OF P) s [backward] by REWRITE_TAC [COUNTABLE_UNION_OF_INC];
    qed by EQ_TAC, forward, backward;
  end;
  forall x.
      (COUNTABLE UNION_OF COUNTABLE UNION_OF P) x <=>
      (COUNTABLE UNION_OF P) x [sufficient] by X_GEN_TAC `s:A->bool`, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let COUNTABLE_INTERSECTION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        COUNTABLE INTERSECTION_OF COUNTABLE INTERSECTION_OF P =
        COUNTABLE INTERSECTION_OF P`,
  ("@binding:Library/card.ml:2077:4:COUNTABLE_INTERSECTION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (COUNTABLE INTERSECTION_OF COUNTABLE INTERSECTION_OF P =
COUNTABLE INTERSECTION_OF P) by REWRITE_TAC [COMPL_COMPL; ETA_AX; REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] COUNTABLE_INTERSECTION_OF_COMPLEMENT; COUNTABLE_UNION_OF_IDEMPOT];
|miz}));;

let COUNTABLE_UNION_OF_UNIONS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        COUNTABLE u /\ (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
        ==> (COUNTABLE UNION_OF P) (UNIONS u)`,
  ("@binding:Library/card.ml:2085:4:COUNTABLE_UNION_OF_UNIONS:0", {miz|!(P:(A->bool)->bool) u. (COUNTABLE u /\ (forall s. s IN u ==> (COUNTABLE UNION_OF P) s)
==> (COUNTABLE UNION_OF P) (UNIONS u))
proof
  let P u be (A->bool)->bool;
  assume COUNTABLE u /\ (forall s. s IN u ==> (COUNTABLE UNION_OF P) s) [hyp];
  exists u'.
      COUNTABLE u' /\
      (forall c. c IN u' ==> (COUNTABLE UNION_OF P) c) /\
      UNIONS u' = UNIONS u [sufficient3]
  proof
    take u;
  qed by ASM_REWRITE_TAC [], hyp;
  (\s.
       exists u.
           COUNTABLE u /\
           (forall c. c IN u ==> (COUNTABLE UNION_OF P) c) /\
           UNIONS u = s)
  (UNIONS u) [sufficient2] by REWRITE_TAC [], sufficient3;
  (COUNTABLE UNION_OF COUNTABLE UNION_OF P) (UNIONS u) [sufficient] by ONCE_REWRITE_TAC [UNION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM COUNTABLE_UNION_OF_IDEMPOT], sufficient;
|miz}));;

let COUNTABLE_UNION_OF_UNION = Miz3_inline.prove
 (`!P s t. (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
           ==> (COUNTABLE UNION_OF P) (s UNION t)`,
  ("@binding:Library/card.ml:2093:4:COUNTABLE_UNION_OF_UNION:0", {miz|!(P:(?166817->bool)->bool) s t. ((COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
==> (COUNTABLE UNION_OF P) (s UNION t))
proof
  let P be (?166817->bool)->bool;
  let s t be ?166817->bool;
  assume (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t [hyp];
  COUNTABLE {s, t} /\
  (forall s'. s' IN {s, t} ==> (COUNTABLE UNION_OF P) s') [sufficient2] by (ASM_REWRITE_TAC [COUNTABLE_INSERT; FORALL_IN_INSERT] THEN REWRITE_TAC [COUNTABLE_EMPTY; NOT_IN_EMPTY]), hyp;
  (COUNTABLE UNION_OF P) (UNIONS {s, t}) [sufficient] by MATCH_MP_TAC COUNTABLE_UNION_OF_UNIONS, sufficient2;
qed by REWRITE_TAC [GSYM UNIONS_2], sufficient;
|miz}));;

let COUNTABLE_INTERSECTION_OF_INTERS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        COUNTABLE u /\ (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
        ==> (COUNTABLE INTERSECTION_OF P) (INTERS u)`,
  ("@binding:Library/card.ml:2101:4:COUNTABLE_INTERSECTION_OF_INTERS:0", {miz|!(P:(A->bool)->bool) u. (COUNTABLE u /\ (forall s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
==> (COUNTABLE INTERSECTION_OF P) (INTERS u))
proof
  let P u be (A->bool)->bool;
  assume COUNTABLE u /\ (forall s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s) [hyp];
  exists u'.
      COUNTABLE u' /\
      (forall c. c IN u' ==> (COUNTABLE INTERSECTION_OF P) c) /\
      INTERS u' = INTERS u [sufficient3]
  proof
    take u;
  qed by ASM_REWRITE_TAC [], hyp;
  (\s.
       exists u.
           COUNTABLE u /\
           (forall c. c IN u ==> (COUNTABLE INTERSECTION_OF P) c) /\
           INTERS u = s)
  (INTERS u) [sufficient2] by REWRITE_TAC [], sufficient3;
  (COUNTABLE INTERSECTION_OF COUNTABLE INTERSECTION_OF P) (INTERS u) [sufficient] by ONCE_REWRITE_TAC [INTERSECTION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM COUNTABLE_INTERSECTION_OF_IDEMPOT], sufficient;
|miz}));;

let COUNTABLE_INTERSECTION_OF_INTER = Miz3_inline.prove
 (`!P s t. (COUNTABLE INTERSECTION_OF P) s /\ (COUNTABLE INTERSECTION_OF P) t
           ==> (COUNTABLE INTERSECTION_OF P) (s INTER t)`,
  ("@binding:Library/card.ml:2110:4:COUNTABLE_INTERSECTION_OF_INTER:0", {miz|!(P:(?166889->bool)->bool) s t. ((COUNTABLE INTERSECTION_OF P) s /\ (COUNTABLE INTERSECTION_OF P) t
==> (COUNTABLE INTERSECTION_OF P) (s INTER t))
proof
  let P be (?166889->bool)->bool;
  let s t be ?166889->bool;
  assume (COUNTABLE INTERSECTION_OF P) s /\ (COUNTABLE INTERSECTION_OF P) t [hyp];
  COUNTABLE {s, t} /\
  (forall s'. s' IN {s, t} ==> (COUNTABLE INTERSECTION_OF P) s') [sufficient2] by (ASM_REWRITE_TAC [COUNTABLE_INSERT; FORALL_IN_INSERT] THEN REWRITE_TAC [COUNTABLE_EMPTY; NOT_IN_EMPTY]), hyp;
  (COUNTABLE INTERSECTION_OF P) (INTERS {s, t}) [sufficient] by MATCH_MP_TAC COUNTABLE_INTERSECTION_OF_INTERS, sufficient2;
qed by REWRITE_TAC [GSYM INTERS_2], sufficient;
|miz}));;

let COUNTABLE_UNION_OF_INTER_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
                   ==> (COUNTABLE UNION_OF P) (s INTER t)) <=>
        (!s t. P s /\ P t ==> (COUNTABLE UNION_OF P) (s INTER t))`,
  ("@binding:Library/card.ml:2118:4:COUNTABLE_UNION_OF_INTER_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
     ==> (COUNTABLE UNION_OF P) (s INTER t)) <=>
(forall s t. P s /\ P t ==> (COUNTABLE UNION_OF P) (s INTER t)))
proof
  let P be (A->bool)->bool;
  (forall s t.
       (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
       ==> (COUNTABLE UNION_OF P) (s INTER t))
  ==> (forall s t. P s /\ P t ==> (COUNTABLE UNION_OF P) (s INTER t)) [forward] by MESON_TAC [COUNTABLE_UNION_OF_INC];
  now [backward]
    assume forall s t. P s /\ P t ==> (COUNTABLE UNION_OF P) (s INTER t) [hyp];
    thus forall s t.
        (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
        ==> (COUNTABLE UNION_OF P) (s INTER t)
    proof
      let s t be A->bool;
      now [sufficient3]
        let u' u be (A->bool)->bool;
        assume COUNTABLE u [hyp2];
        assume forall c. c IN u ==> P c [hyp3];
        assume s = UNIONS u [hyp4];
        assume COUNTABLE u' [hyp5];
        assume forall c. c IN u' ==> P c [hyp6];
        assume t = UNIONS u' [hyp7];
        thus (COUNTABLE UNION_OF P) (s INTER t)
        proof
          (COUNTABLE UNION_OF P)
          (UNIONS {UNIONS {x INTER x' | x' IN u'} | x IN u}) [sufficient4] by REPLICATE_TAC 2
            (then_
               (then_ (MATCH_MP_TAC COUNTABLE_UNION_OF_UNIONS)
                  (ASM_SIMP_TAC [SIMPLE_IMAGE; COUNTABLE_IMAGE; FORALL_IN_IMAGE]))
               (REPEAT STRIP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
        qed by ASM_REWRITE_TAC [INTER_UNIONS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient4;
      end;
      (exists u. COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) /\
      (exists u. COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = t)
      ==> (COUNTABLE UNION_OF P) (s INTER t) [sufficient2] by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), hyp, sufficient3;
      (\s.
           exists u.
               COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      s /\
      (\s.
           exists u.
               COUNTABLE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      t
      ==> (COUNTABLE UNION_OF P) (s INTER t) [sufficient] by REWRITE_TAC [], sufficient2;
    qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [UNION_OF], hyp, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let COUNTABLE_UNION_OF_INTER = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s INTER t))
        ==> (!s t. (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
                   ==> (COUNTABLE UNION_OF P) (s INTER t))`,
  ("@binding:Library/card.ml:2134:4:COUNTABLE_UNION_OF_INTER:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s INTER t))
==> (forall s t.
         (COUNTABLE UNION_OF P) s /\ (COUNTABLE UNION_OF P) t
         ==> (COUNTABLE UNION_OF P) (s INTER t))) by (REWRITE_TAC [COUNTABLE_UNION_OF_INTER_EQ] THEN MESON_TAC [COUNTABLE_UNION_OF_INC]);
|miz}));;

let COUNTABLE_INTERSECTION_OF_UNION_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (COUNTABLE INTERSECTION_OF P) s /\
               (COUNTABLE INTERSECTION_OF P) t
               ==> (COUNTABLE INTERSECTION_OF P) (s UNION t)) <=>
        (!s t. P s /\ P t ==> (COUNTABLE INTERSECTION_OF P) (s UNION t))`,
  ("@binding:Library/card.ml:2142:4:COUNTABLE_INTERSECTION_OF_UNION_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (COUNTABLE INTERSECTION_OF P) s /\ (COUNTABLE INTERSECTION_OF P) t
     ==> (COUNTABLE INTERSECTION_OF P) (s UNION t)) <=>
(forall s t. P s /\ P t ==> (COUNTABLE INTERSECTION_OF P) (s UNION t)))
proof
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF ((:A) DIFF s UNION (:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF
                ((:A) DIFF ((:A) DIFF s) UNION (:A) DIFF ((:A) DIFF t)))) [sufficient5] by REWRITE_TAC [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`; COMPL_COMPL];
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient4] by REWRITE_TAC
    [SET_RULE
       `s INTER t = UNIV DIFF ((UNIV DIFF s) UNION (UNIV DIFF t))`], sufficient5;
  forall P.
      (forall s t.
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) s /\
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient3] by REWRITE_TAC [COUNTABLE_UNION_OF_INTER_EQ], sufficient4;
  forall P.
      (forall s t.
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient2] by REWRITE_TAC
    [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`], sufficient3;
  forall P.
      (forall s t.
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (COUNTABLE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) <=>
      (forall s t.
           P s /\ P t
           ==> (COUNTABLE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) [sufficient] by REWRITE_TAC
    [SET_RULE
       `UNIV DIFF (s UNION t) = (UNIV DIFF s) INTER (UNIV DIFF t)`], sufficient2;
qed by ONCE_REWRITE_TAC [COUNTABLE_INTERSECTION_OF_COMPLEMENT], sufficient;
|miz}));;

let COUNTABLE_INTERSECTION_OF_UNION = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s UNION t))
        ==> (!s t. (COUNTABLE INTERSECTION_OF P) s /\
                   (COUNTABLE INTERSECTION_OF P) t
                   ==> (COUNTABLE INTERSECTION_OF P) (s UNION t))`,
  ("@binding:Library/card.ml:2158:4:COUNTABLE_INTERSECTION_OF_UNION:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s UNION t))
==> (forall s t.
         (COUNTABLE INTERSECTION_OF P) s /\
         (COUNTABLE INTERSECTION_OF P) t
         ==> (COUNTABLE INTERSECTION_OF P) (s UNION t))) by (REWRITE_TAC [COUNTABLE_INTERSECTION_OF_UNION_EQ] THEN MESON_TAC [COUNTABLE_INTERSECTION_OF_INC]);
|miz}));;

let COUNTABLE_INTERSECTION_OF_UNIONS_NONEMPTY = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (!s t. P s /\ P t ==> P (s UNION t)) /\
        FINITE u /\ ~(u = {}) /\
        (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
        ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)`,
  ("@binding:Library/card.ml:2167:4:COUNTABLE_INTERSECTION_OF_UNIONS_NONEMPTY:0", {miz|(!(P :(A->bool)->bool).
 !u.
     (!s t. P s /\ P t ==> P (s UNION t)) /\
     FINITE u /\
     ~(u = {}) /\
     (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
     ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) [1]
proof
  (!(P :(A->bool)->bool).
   (!s. P s ==> (!t. P t ==> P (s UNION t)))
   ==> (!u.
            FINITE u
            ==> ~(u = {})
            ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u))) [2]
  proof
    let P be (A->bool)->bool;
    (!s. P s ==> (!t. P t ==> P (s UNION t)))
    ==> (!u.
    FINITE u
    ==> ~(u = {})
    ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
    ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) [3]
    proof
      assume !s. P s ==> (!t. P t ==> P (s UNION t)) [4];
      (!s t. P s /\ P t ==> P (s UNION t))
      ==> (!u.
               FINITE u
               ==> ~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
               ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) [5]
      proof
        assume !s t. P s /\ P t ==> P (s UNION t) [6];
        !s u.
            (~(u = {})
             ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
             ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE INTERSECTION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (s INSERT u)) [7]
        proof
          let s be A->bool;
          let u be (A->bool)->bool;
          u = {}
          ==> (~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
               ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
              ~(s IN u) /\
              FINITE u
          ==> (COUNTABLE INTERSECTION_OF P) s /\
              (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
          ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (s INSERT u)) [8]
          proof
            assume u = {} [9];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [UNIONS_1]),6,9;
          ~(u = {})
          ==> (~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
               ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
              ~(s IN u) /\
              FINITE u
          ==> (COUNTABLE INTERSECTION_OF P) s /\
              (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
          ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (s INSERT u)) [10]
          proof
            assume ~(u = {}) [11];
            (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) s
            ==> FINITE u
            ==> ~(s IN u)
            ==> ((!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
                 ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u))
            ==> (COUNTABLE INTERSECTION_OF P) (s UNION UNIONS u) [12]
            proof
              assume !s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s [13];
              assume (COUNTABLE INTERSECTION_OF P) s [14];
              assume FINITE u [15];
              assume ~(s IN u) [16];
              assume (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
                     ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u) [17];
              (COUNTABLE INTERSECTION_OF P) s /\
              (COUNTABLE INTERSECTION_OF P) (UNIONS u) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,11,17,16,15,14,13;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP COUNTABLE_INTERSECTION_OF_UNION))),6,11,17,16,15,14,13,18;
            ((!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
             ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE INTERSECTION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) (s UNION UNIONS u) [19]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,11,12;
            ((!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
             ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE INTERSECTION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (s INSERT u)) [20]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNIONS_INSERT]),6,11,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [UNIONS_1]),6,11,20;
        qed
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "u:(A->bool)->bool = {}")),6,8,10;
        !x u.
            (~(u = {})
             ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
             ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
            ~(x IN u) /\
            FINITE u
            ==> (COUNTABLE INTERSECTION_OF P) x /\
                (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
            ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (x INSERT u)) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:A->bool"; parse_term "u:(A->bool)->bool"]),6,7;
        (~(({} :(A->bool)->bool) = ({} :(A->bool)->bool))
         ==> (!s.
                  s IN ({} :(A->bool)->bool)
                  ==> (COUNTABLE INTERSECTION_OF P) s)
         ==> (COUNTABLE INTERSECTION_OF P)
             (UNIONS ({} :(A->bool)->bool))) /\
        (!x u.
             (~(u = ({} :(A->bool)->bool))
              ==> (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
              ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) /\
             ~(x IN u) /\
             FINITE u
             ==> ~(x INSERT u = ({} :(A->bool)->bool))
             ==> (!s.
                      s IN x INSERT u
                      ==> (COUNTABLE INTERSECTION_OF P) s)
             ==> (COUNTABLE INTERSECTION_OF P) (UNIONS (x INSERT u))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_INSERT_EMPTY]),6,21;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IMP_IMP; RIGHT_IMP_FORALL_THM])),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let COUNTABLE_INTERSECTION_OF_UNIONS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (COUNTABLE INTERSECTION_OF P) {} /\
        (!s t. P s /\ P t ==> P (s UNION t)) /\
        FINITE u /\
        (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
        ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)`,
  ("@binding:Library/card.ml:2185:4:COUNTABLE_INTERSECTION_OF_UNIONS:0", {miz|(!(P :(A->bool)->bool).
 !u.
     (COUNTABLE INTERSECTION_OF P) {} /\
     (!s t. P s /\ P t ==> P (s UNION t)) /\
     FINITE u /\
     (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
     ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u)) [1]
proof
  let P u be (A->bool)->bool;
  (COUNTABLE INTERSECTION_OF P) {}
  ==> (!s t. P s /\ P t ==> P (s UNION t)) /\
      FINITE u /\
      (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
  ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u) [2]
  proof
    assume (COUNTABLE INTERSECTION_OF P) {} [3];
    u = {}
    ==> (!s t. P s /\ P t ==> P (s UNION t)) /\
    FINITE u /\
    (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
    ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u) [4]
    proof
      assume u = {} [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [UNIONS_0]),3,5;
    ~(u = {})
    ==> (!s t. P s /\ P t ==> P (s UNION t)) /\
    FINITE u /\
    (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
    ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u) [6]
    proof
      assume ~(u = {}) [7];
      (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s)
      ==> FINITE u
      ==> (!s t. P s /\ P t ==> P (s UNION t))
      ==> (COUNTABLE INTERSECTION_OF P) (UNIONS u) [8]
      proof
        assume !s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s [9];
        assume FINITE u [10];
        assume !s t. P s /\ P t ==> P (s UNION t) [11];
        (!s t. P s /\ P t ==> P (s UNION t)) /\
        FINITE u /\
        ~(u = {}) /\
        (!s. s IN u ==> (COUNTABLE INTERSECTION_OF P) s) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_INTERSECTION_OF_UNIONS_NONEMPTY),3,7,11,10,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "u:(A->bool)->bool = {}")),3,4,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let COUNTABLE_UNION_OF_INTERS_NONEMPTY = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (!s t. P s /\ P t ==> P (s INTER t)) /\
        FINITE u /\ ~(u = {}) /\
        (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
        ==> (COUNTABLE UNION_OF P) (INTERS u)`,
  ("@binding:Library/card.ml:2199:4:COUNTABLE_UNION_OF_INTERS_NONEMPTY:0", {miz|(!(P :(A->bool)->bool).
 !u.
     (!s t. P s /\ P t ==> P (s INTER t)) /\
     FINITE u /\
     ~(u = {}) /\
     (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
     ==> (COUNTABLE UNION_OF P) (INTERS u)) [1]
proof
  (!(P :(A->bool)->bool).
   (!s. P s ==> (!t. P t ==> P (s INTER t)))
   ==> (!u.
            FINITE u
            ==> ~(u = {})
            ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) (INTERS u))) [2]
  proof
    let P be (A->bool)->bool;
    (!s. P s ==> (!t. P t ==> P (s INTER t)))
    ==> (!u.
    FINITE u
    ==> ~(u = {})
    ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
    ==> (COUNTABLE UNION_OF P) (INTERS u)) [3]
    proof
      assume !s. P s ==> (!t. P t ==> P (s INTER t)) [4];
      (!s t. P s /\ P t ==> P (s INTER t))
      ==> (!u.
               FINITE u
               ==> ~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
               ==> (COUNTABLE UNION_OF P) (INTERS u)) [5]
      proof
        assume !s t. P s /\ P t ==> P (s INTER t) [6];
        !s u.
            (~(u = {})
             ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
             ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE UNION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) (INTERS (s INSERT u)) [7]
        proof
          let s be A->bool;
          let u be (A->bool)->bool;
          u = {}
          ==> (~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
               ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
              ~(s IN u) /\
              FINITE u
          ==> (COUNTABLE UNION_OF P) s /\
              (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
          ==> (COUNTABLE UNION_OF P) (INTERS (s INSERT u)) [8]
          proof
            assume u = {} [9];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [INTERS_1]),6,9;
          ~(u = {})
          ==> (~(u = {})
               ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
               ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
              ~(s IN u) /\
              FINITE u
          ==> (COUNTABLE UNION_OF P) s /\
              (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
          ==> (COUNTABLE UNION_OF P) (INTERS (s INSERT u)) [10]
          proof
            assume ~(u = {}) [11];
            (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) s
            ==> FINITE u
            ==> ~(s IN u)
            ==> ((!s. s IN u ==> (COUNTABLE UNION_OF P) s)
                 ==> (COUNTABLE UNION_OF P) (INTERS u))
            ==> (COUNTABLE UNION_OF P) (s INTER INTERS u) [12]
            proof
              assume !s. s IN u ==> (COUNTABLE UNION_OF P) s [13];
              assume (COUNTABLE UNION_OF P) s [14];
              assume FINITE u [15];
              assume ~(s IN u) [16];
              assume (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
                     ==> (COUNTABLE UNION_OF P) (INTERS u) [17];
              (COUNTABLE UNION_OF P) s /\
              (COUNTABLE UNION_OF P) (INTERS u) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,11,17,16,15,14,13;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP COUNTABLE_UNION_OF_INTER))),6,11,17,16,15,14,13,18;
            ((!s. s IN u ==> (COUNTABLE UNION_OF P) s)
             ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE UNION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) (s INTER INTERS u) [19]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,11,12;
            ((!s. s IN u ==> (COUNTABLE UNION_OF P) s)
             ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
            ~(s IN u) /\
            FINITE u
            ==> (COUNTABLE UNION_OF P) s /\
                (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) (INTERS (s INSERT u)) [20]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INTERS_INSERT]),6,11,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INTERS_1]),6,11,20;
        qed
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "u:(A->bool)->bool = {}")),6,8,10;
        !x u.
            (~(u = {})
             ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
             ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
            ~(x IN u) /\
            FINITE u
            ==> (COUNTABLE UNION_OF P) x /\
                (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
            ==> (COUNTABLE UNION_OF P) (INTERS (x INSERT u)) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:A->bool"; parse_term "u:(A->bool)->bool"]),6,7;
        (~(({} :(A->bool)->bool) = ({} :(A->bool)->bool))
         ==> (!s.
                  s IN ({} :(A->bool)->bool)
                  ==> (COUNTABLE UNION_OF P) s)
         ==> (COUNTABLE UNION_OF P) (INTERS ({} :(A->bool)->bool))) /\
        (!x u.
             (~(u = ({} :(A->bool)->bool))
              ==> (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
              ==> (COUNTABLE UNION_OF P) (INTERS u)) /\
             ~(x IN u) /\
             FINITE u
             ==> ~(x INSERT u = ({} :(A->bool)->bool))
             ==> (!s. s IN x INSERT u ==> (COUNTABLE UNION_OF P) s)
             ==> (COUNTABLE UNION_OF P) (INTERS (x INSERT u))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_INSERT_EMPTY]),6,21;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IMP_IMP; RIGHT_IMP_FORALL_THM])),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let COUNTABLE_UNION_OF_INTERS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (COUNTABLE UNION_OF P) (:A) /\
        (!s t. P s /\ P t ==> P (s INTER t)) /\
        FINITE u /\
        (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
        ==> (COUNTABLE UNION_OF P) (INTERS u)`,
  ("@binding:Library/card.ml:2217:4:COUNTABLE_UNION_OF_INTERS:0", {miz|!P u.
    (COUNTABLE UNION_OF P) (:A) /\
    (!s t. P s /\ P t ==> P (s INTER t)) /\
    FINITE u /\
    (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
    ==> (COUNTABLE UNION_OF P) (INTERS u) [1]
proof
  let P u be (A->bool)->bool;
  (COUNTABLE UNION_OF P) (:A)
  ==> (!s t. P s /\ P t ==> P (s INTER t)) /\
      FINITE u /\
      (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
  ==> (COUNTABLE UNION_OF P) (INTERS u) [2]
  proof
    assume (COUNTABLE UNION_OF P) (:A) [3];
    u = {}
    ==> (!s t. P s /\ P t ==> P (s INTER t)) /\
    FINITE u /\
    (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
    ==> (COUNTABLE UNION_OF P) (INTERS u) [4]
    proof
      assume u = {} [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [INTERS_0]),3,5;
    ~(u = {})
    ==> (!s t. P s /\ P t ==> P (s INTER t)) /\
    FINITE u /\
    (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
    ==> (COUNTABLE UNION_OF P) (INTERS u) [6]
    proof
      assume ~(u = {}) [7];
      (!s. s IN u ==> (COUNTABLE UNION_OF P) s)
      ==> FINITE u
      ==> (!s t. P s /\ P t ==> P (s INTER t))
      ==> (COUNTABLE UNION_OF P) (INTERS u) [8]
      proof
        assume !s. s IN u ==> (COUNTABLE UNION_OF P) s [9];
        assume FINITE u [10];
        assume !s t. P s /\ P t ==> P (s INTER t) [11];
        (!s t. P s /\ P t ==> P (s INTER t)) /\
        FINITE u /\
        ~(u = {}) /\
        (!s. s IN u ==> (COUNTABLE UNION_OF P) s) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_UNION_OF_INTERS_NONEMPTY),3,7,11,10,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "u:(A->bool)->bool = {}")),3,4,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let COUNTABLE_DISJOINT_UNION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        ((COUNTABLE INTER pairwise DISJOINT) UNION_OF
         (COUNTABLE INTER pairwise DISJOINT) UNION_OF P) =
        (COUNTABLE INTER pairwise DISJOINT) UNION_OF P`,
  ("@binding:Library/card.ml:2231:4:COUNTABLE_DISJOINT_UNION_OF_IDEMPOT:0", {miz|(!(P :(A->bool)->bool).
 (COUNTABLE INTER pairwise DISJOINT) UNION_OF
 (COUNTABLE INTER pairwise DISJOINT) UNION_OF
 P =
 (COUNTABLE INTER pairwise DISJOINT) UNION_OF P) [1]
proof
  let P be (A->bool)->bool;
  !s.
      ((COUNTABLE INTER pairwise DISJOINT) UNION_OF
       (COUNTABLE INTER pairwise DISJOINT) UNION_OF
       P)
      s =
      ((COUNTABLE INTER pairwise DISJOINT) UNION_OF P) s [2]
  proof
    let s be A->bool;
    !u.
    (COUNTABLE u /\ pairwise DISJOINT u) /\
    (!c.
    c IN u
    ==> (?u.
            (COUNTABLE u /\ pairwise DISJOINT u) /\
            (!c. c IN u ==> P c) /\
            UNIONS u = c)) /\
    UNIONS u = s
    ==> (?u.
       (COUNTABLE u /\ pairwise DISJOINT u) /\
       (!c. c IN u ==> P c) /\
       UNIONS u = s) [3]
    proof
      let u be (A->bool)->bool;
      COUNTABLE u /\ pairwise DISJOINT u
      ==> (!c.
               c IN u
               ==> (?u.
                        (COUNTABLE u /\ pairwise DISJOINT u) /\
                        (!c. c IN u ==> P c) /\
                        UNIONS u = c)) /\
          UNIONS u = s
      ==> (?u.
               (COUNTABLE u /\ pairwise DISJOINT u) /\
               (!c. c IN u ==> P c) /\
               UNIONS u = s) [4]
      proof
        assume COUNTABLE u /\ pairwise DISJOINT u [5];
        !f.
            (!c.
                 c IN u
                 ==> (COUNTABLE (f c) /\ pairwise DISJOINT (f c)) /\
                     (!c'. c' IN f c ==> P c') /\
                     UNIONS (f c) = c)
            ==> (?u'.
                     (COUNTABLE u' /\ pairwise DISJOINT u') /\
                     (!c. c IN u' ==> P c) /\
                     UNIONS u' = UNIONS u) [6]
        proof
          let f be (A->bool)->(A->bool)->bool;
          (!c.
               c IN u
               ==> (COUNTABLE (f c) /\ pairwise DISJOINT (f c)) /\
                   (!c'. c' IN f c ==> P c') /\
                   UNIONS (f c) = c)
          ==> (?u'.
                   (COUNTABLE u' /\ pairwise DISJOINT u') /\
                   (!c. c IN u' ==> P c) /\
                   UNIONS u' = UNIONS u) [7]
          proof
            assume !c.
                       c IN u
                       ==> (COUNTABLE (f c) /\ pairwise DISJOINT (f c)) /\
                           (!c'. c' IN f c ==> P c') /\
                           UNIONS (f c) = c [8];
            !s1 s2 t1 t2.
                t2 IN f s2
                ==> s2 IN u
                ==> t1 IN f s1
                ==> s1 IN u
                ==> ~(s1,t1 = s2,t2)
                ==> ~(t1 = t2)
                ==> DISJOINT t1 t2 [9]
            proof
              let s1 s2 t1 t2 be A->bool;
              assume t2 IN f s2 [10];
              assume s2 IN u [11];
              assume t1 IN f s1 [12];
              assume s1 IN u [13];
              s2 = s1 ==> ~(t1 = t2) ==> DISJOINT t1 t2 [14]
              proof
                assume s2 = s1 [15];
                s2 = s1
                ==> t2 IN f s2
                ==> s2 IN u
                ==> t1 IN f s1
                ==> s1 IN u
                ==> (!c.
                         c IN u
                         ==> (COUNTABLE (f c) /\
                              (!x y.
                                   x IN f c /\ y IN f c /\ ~(x = y)
                                   ==> DISJOINT x y)) /\
                             (!c'. c' IN f c ==> P c') /\
                             UNIONS (f c) = c)
                ==> COUNTABLE u /\
                    (!x y.
                         x IN u /\ y IN u /\ ~(x = y) ==> DISJOINT x y)
                ==> ~(t1 = t2)
                ==> DISJOINT t1 t2 [16]
                proof
                  assume s2 = s1 [17];
                  assume t2 IN f s2 [18];
                  assume s2 IN u [19];
                  assume t1 IN f s1 [20];
                  assume s1 IN u [21];
                  assume !c.
                             c IN u
                             ==> (COUNTABLE (f c) /\
                                  (!x y.
                                       x IN f c /\ y IN f c /\ ~(x = y)
                                       ==> DISJOINT x y)) /\
                                 (!c'. c' IN f c ==> P c') /\
                                 UNIONS (f c) = c [22];
                  assume COUNTABLE u /\
                         (!x y.
                              x IN u /\ y IN u /\ ~(x = y)
                              ==> DISJOINT x y) [23];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),23,22,21,20,19,18,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [pairwise])),5,8,13,12,11,10,15,16;
              ~(s2 = s1) ==> ~(t1 = t2) ==> DISJOINT t1 t2 [24]
              proof
                assume ~(s2 = s1) [25];
                ~(s2 = s1)
                ==> t2 IN f s2
                ==> s2 IN u
                ==> t1 IN f s1
                ==> s1 IN u
                ==> (!c.
                         c IN u
                         ==> (COUNTABLE (f c) /\
                              (!x y.
                                   x IN f c /\ y IN f c /\ ~(x = y)
                                   ==> DISJOINT x y)) /\
                             (!c'. c' IN f c ==> P c') /\
                             UNIONS (f c) = c)
                ==> COUNTABLE u /\
                    (!x y.
                         x IN u /\ y IN u /\ ~(x = y) ==> DISJOINT x y)
                ==> ~(t1 = t2)
                ==> DISJOINT t1 t2 [26]
                proof
                  assume ~(s2 = s1) [27];
                  assume t2 IN f s2 [28];
                  assume s2 IN u [29];
                  assume t1 IN f s1 [30];
                  assume s1 IN u [31];
                  assume !c.
                             c IN u
                             ==> (COUNTABLE (f c) /\
                                  (!x y.
                                       x IN f c /\ y IN f c /\ ~(x = y)
                                       ==> DISJOINT x y)) /\
                                 (!c'. c' IN f c ==> P c') /\
                                 UNIONS (f c) = c [32];
                  assume COUNTABLE u /\
                         (!x y.
                              x IN u /\ y IN u /\ ~(x = y)
                              ==> DISJOINT x y) [33];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),33,32,31,30,29,28,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [pairwise])),5,8,13,12,11,10,25,26;
              ~(t1 = t2) ==> DISJOINT t1 t2 [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s2:A->bool = s1")),5,8,13,12,11,10,14,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,8,13,12,11,10,34;
            !s.
                s IN u
                ==> (!t.
                         t IN f s
                         ==> (!s'.
                                  s' IN u
                                  ==> (!t'.
                                           t' IN f s'
                                           ==> ~(s,t = s',t')
                                           ==> ~(t = t')
                                           ==> DISJOINT t t'))) [35] by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY (fun x -> then_ (X_GEN_TAC x) DISCH_TAC)
  [parse_term "s1:A->bool";
  parse_term "t1:A->bool";
  parse_term "s2:A->bool";
  parse_term "t2:A->bool"]),5,8,9;
            !x y.
                x IN {s,t | s IN u /\ t IN f s} /\
                y IN {s,t | s IN u /\ t IN f s} /\
                ~(x = y)
                ==> ~(SND x = SND y)
                ==> DISJOINT (SND x) (SND y) [36]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]),5,8,35;
            pairwise
            (\x y. ~(SND x = SND y) ==> DISJOINT (SND x) (SND y))
            {s,t | s IN u /\ t IN f s} [37]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [pairwise]),5,8,36;
            (!s t. s IN u /\ t IN f s ==> P t) /\
            {y | ?s t. (s IN u /\ t IN f s) /\ y IN t} = UNIONS u [38]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,8;
            pairwise
            (\x y. ~(SND x = SND y) ==> DISJOINT (SND x) (SND y))
            {s,t | s IN u /\ t IN f s} /\
            (!s t. s IN u /\ t IN f s ==> P t) /\
            {y | ?s t. (s IN u /\ t IN f s) /\ y IN t} = UNIONS u [39]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,8,37,38;
            pairwise DISJOINT (IMAGE SND {s,t | s IN u /\ t IN f s}) /\
            (!s t. s IN u /\ t IN f s ==> P t) /\
            UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [40]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNIONS_IMAGE; EXISTS_IN_GSPEC; PAIRWISE_IMAGE]),5,8,39;
            pairwise DISJOINT (IMAGE SND {s,t | s IN u /\ t IN f s}) /\
            (!c. c IN IMAGE SND {s,t | s IN u /\ t IN f s} ==> P c) /\
            UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [41]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; FORALL_IN_GSPEC]),5,8,40;
            (COUNTABLE (IMAGE SND {s,t | s IN u /\ t IN f s}) /\
             pairwise DISJOINT (IMAGE SND {s,t | s IN u /\ t IN f s})) /\
            (!c. c IN IMAGE SND {s,t | s IN u /\ t IN f s} ==> P c) /\
            UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [42]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [COUNTABLE_IMAGE; COUNTABLE_PRODUCT_DEPENDENT]),5,8,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE SND {s,t | s IN u /\\ t IN (f:(A->bool)->(A->bool)->bool) s}")),5,8,42;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),5,7;
        !u'.
            (!c.
                 c IN u
                 ==> (COUNTABLE (u' c) /\ pairwise DISJOINT (u' c)) /\
                     (!c'. c' IN u' c ==> P c') /\
                     UNIONS (u' c) = c)
            ==> (?u'.
                     (COUNTABLE u' /\ pairwise DISJOINT u') /\
                     (!c. c IN u' ==> P c) /\
                     UNIONS u' = UNIONS u) [43]
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "f:(A->bool)->(A->bool)->bool")),5,6;
        (!c.
             ?u'.
                 c IN u
                 ==> (COUNTABLE u' /\ pairwise DISJOINT u') /\
                     (!c. c IN u' ==> P c) /\
                     UNIONS u' = c)
        ==> (?u'.
                 (COUNTABLE u' /\ pairwise DISJOINT u') /\
                 (!c. c IN u' ==> P c) /\
                 UNIONS u' = UNIONS u) [44]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM]),5,43;
        (!c.
             c IN u
             ==> (?u.
                      (COUNTABLE u /\ pairwise DISJOINT u) /\
                      (!c. c IN u ==> P c) /\
                      UNIONS u = c))
        ==> (?u'.
                 (COUNTABLE u' /\ pairwise DISJOINT u') /\
                 (!c. c IN u' ==> P c) /\
                 UNIONS u' = UNIONS u) [45]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM]),5,44;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) SUBST1_TAC SYM))),5,45;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4;
    ((\x. COUNTABLE x /\ pairwise DISJOINT x) UNION_OF
    (\x. COUNTABLE x /\ pairwise DISJOINT x) UNION_OF
    P)
    s
    ==> ((\x. COUNTABLE x /\ pairwise DISJOINT x) UNION_OF P) s [46]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM]),3;
    ((COUNTABLE INTER pairwise DISJOINT) UNION_OF
    (COUNTABLE INTER pairwise DISJOINT) UNION_OF
    P)
    s
    ==> ((COUNTABLE INTER pairwise DISJOINT) UNION_OF P) s [47]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SET_RULE (parse_term "s INTER t = \\x. s x /\\ t x")]),46;
    COUNTABLE {s} /\ pairwise DISJOINT {s} [48]
      from REWRITE_TAC [COUNTABLE_SING; PAIRWISE_SING];
    {s} IN COUNTABLE /\ {s} IN pairwise DISJOINT [49]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),48;
    (COUNTABLE INTER pairwise DISJOINT) {s} [50]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INTER; IN_ELIM_THM]),49;
    ((COUNTABLE INTER pairwise DISJOINT) UNION_OF P) s
    ==> ((COUNTABLE INTER pairwise DISJOINT) UNION_OF
    (COUNTABLE INTER pairwise DISJOINT) UNION_OF
    P)
    s [51]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] UNION_OF_INC)),50;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),47,51;
  !x.
      ((COUNTABLE INTER pairwise DISJOINT) UNION_OF
       (COUNTABLE INTER pairwise DISJOINT) UNION_OF
       P)
      x =
      ((COUNTABLE INTER pairwise DISJOINT) UNION_OF P) x [52]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "s:A->bool")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),52;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A countable chain has an "equivalent" omega-chain.                        *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_ASCENDING_CHAIN = Miz3_inline.prove
 (`!f:(A->bool)->bool.
        COUNTABLE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> ?u. (!n. u(n) IN f) /\ (!n. u(n) SUBSET u(SUC n)) /\
                UNIONS {u n | n IN (:num)} = UNIONS f`,
  ("@binding:Library/card.ml:2266:4:COUNTABLE_ASCENDING_CHAIN:0", {miz|!(f:(A->bool)->bool). (COUNTABLE f /\
~(f = {}) /\
(forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
==> (exists u.
         (forall n. u n IN f) /\
         (forall n. u n SUBSET u (SUC n)) /\
         UNIONS {u n | n IN (:num)} = UNIONS f))
proof
  let f be (A->bool)->bool;
  assume COUNTABLE f /\
  ~(f = {}) /\
  (forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s) [hyp];
  now [sufficient3]
    let b be num->A->bool;
    thus f = IMAGE b (:num)
    ==> (exists u.
             (forall n. u n IN f) /\
             (forall n. u n SUBSET u (SUC n)) /\
             UNIONS {u n | n IN (:num)} = UNIONS f)
    proof
      now [sufficient4]
        assume IMAGE b (:num) = f [hyp2];
        thus exists u.
            (forall n. u n IN f) /\
            (forall n. u n SUBSET u (SUC n)) /\
            UNIONS {u n | n IN (:num)} = UNIONS f
        proof
          take \n. UNIONS (IMAGE b (0..n));
          forall n. UNIONS (IMAGE b (0..n)) IN f [branch]
          proof
            UNIONS (IMAGE b (0..0)) IN f [base]
            proof
              UNIONS {b 0} IN f [sufficient6] by (REWRITE_TAC [UNIONS_0; UNIONS_INSERT; UNION_EMPTY] THEN ASM SET_TAC []), hyp, hyp2;
            qed by ASM_REWRITE_TAC [NUMSEG_CLAUSES; LE_0; IMAGE_CLAUSES], hyp, hyp2, sufficient6;
            now [step]
              let n be num;
              assume UNIONS (IMAGE b (0..n)) IN f [hyp3];
              thus UNIONS (IMAGE b (0..SUC n)) IN f
              proof
                b (SUC n) IN f /\
                (UNIONS (IMAGE b (0..n)) SUBSET b (SUC n) \/
                 b (SUC n) SUBSET UNIONS (IMAGE b (0..n))) [sufficient10] by ASM SET_TAC [], hyp, hyp2, hyp3;
                b (SUC n) IN f /\
                UNIONS (IMAGE b (0..n)) IN f /\
                (b (SUC n) UNION UNIONS (IMAGE b (0..n)) = b (SUC n) \/
                 b (SUC n) UNION UNIONS (IMAGE b (0..n)) = UNIONS (IMAGE b (0..n))) [sufficient9] by ASM_REWRITE_TAC
                  [SET_RULE `a UNION b = a <=> b SUBSET a`;
                  SET_RULE `a UNION b = b <=> a SUBSET b`], hyp, hyp2, hyp3, sufficient10;
                b (SUC n) UNION UNIONS (IMAGE b (0..n)) IN f [sufficient8] by MATCH_MP_TAC
                  (MESON []
                     `a IN f /\ b IN f /\ (a UNION b = a \/ a UNION b = b)
                      ==> (a UNION b) IN f`), sufficient9;
                UNIONS (b (SUC n) INSERT IMAGE b (0..n)) IN f [sufficient7] by REWRITE_TAC [UNIONS_0; UNIONS_INSERT; UNION_EMPTY], sufficient8;
              qed by ASM_REWRITE_TAC [NUMSEG_CLAUSES; LE_0; IMAGE_CLAUSES], hyp, hyp2, hyp3, sufficient7;
            end;
          qed by INDUCT_TAC, base, step;
          forall n. UNIONS (IMAGE b (0..n)) SUBSET UNIONS (IMAGE b (0..SUC n)) [branch2]
          proof
            let n be num;
          qed by (REWRITE_TAC [NUMSEG_CLAUSES; LE_0] THEN SET_TAC []), hyp, hyp2;
          UNIONS {UNIONS (IMAGE b (0..n)) | n IN (:num)} = UNIONS f [branch3]
          proof
            {a | exists n.
                     n IN (:num) /\ a IN {y | exists x. x IN 0..n /\ y IN b x}} =
            {y | exists x. x IN (:num) /\ y IN b x} [sufficient12] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_UNIV; IN_NUMSEG; LE_0] THEN MESON_TAC [LE_REFL]), hyp, hyp2;
            UNIONS {UNIONS (IMAGE b (0..n)) | n IN (:num)} =
            UNIONS (IMAGE b (:num)) [sufficient11] by REWRITE_TAC [UNIONS_GSPEC; UNIONS_IMAGE], sufficient12;
          qed by EXPAND_TAC "f", hyp, hyp2, sufficient11;
          (forall n. UNIONS (IMAGE b (0..n)) IN f) /\
          (forall n. UNIONS (IMAGE b (0..n)) SUBSET UNIONS (IMAGE b (0..SUC n))) /\
          UNIONS {UNIONS (IMAGE b (0..n)) | n IN (:num)} = UNIONS f [sufficient5] by REPEAT CONJ_TAC, hyp, hyp2, branch, branch2, branch3;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
      end;
    qed by DISCH_THEN ((o) ASSUME_TAC SYM), hyp, sufficient4;
  end;
  forall f'.
      f = IMAGE f' (:num)
      ==> (exists u.
               (forall n. u n IN f) /\
               (forall n. u n SUBSET u (SUC n)) /\
               UNIONS {u n | n IN (:num)} = UNIONS f) [sufficient2] by X_GEN_TAC `b:num->A->bool`, hyp, sufficient3;
  (COUNTABLE f /\ ~(f = {}) ==> (exists f'. f = IMAGE f' (:num)))
  ==> (exists u.
           (forall n. u n IN f) /\
           (forall n. u n SUBSET u (SUC n)) /\
           UNIONS {u n | n IN (:num)} = UNIONS f) [sufficient] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, sufficient2;
qed by MP_TAC (ISPEC `f:(A->bool)->bool` COUNTABLE_AS_IMAGE), hyp, sufficient;
|miz}));;

let COUNTABLE_DESCENDING_CHAIN = Miz3_inline.prove
 (`!f:(A->bool)->bool.

        COUNTABLE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> ?u. (!n. u(n) IN f) /\ (!n. u(SUC n) SUBSET u(n)) /\
                INTERS {u n | n IN (:num)} = INTERS f`,
  ("@binding:Library/card.ml:2293:4:COUNTABLE_DESCENDING_CHAIN:0", {miz|!(f:(A->bool)->bool). (COUNTABLE f /\
~(f = {}) /\
(forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
==> (exists u.
         (forall n. u n IN f) /\
         (forall n. u (SUC n) SUBSET u n) /\
         INTERS {u n | n IN (:num)} = INTERS f))
proof
  let f be (A->bool)->bool;
  assume COUNTABLE f /\
  ~(f = {}) /\
  (forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s) [hyp];
  now [sufficient3]
    let b be num->A->bool;
    thus f = IMAGE b (:num)
    ==> (exists u.
             (forall n. u n IN f) /\
             (forall n. u (SUC n) SUBSET u n) /\
             INTERS {u n | n IN (:num)} = INTERS f)
    proof
      now [sufficient4]
        assume IMAGE b (:num) = f [hyp2];
        thus exists u.
            (forall n. u n IN f) /\
            (forall n. u (SUC n) SUBSET u n) /\
            INTERS {u n | n IN (:num)} = INTERS f
        proof
          take \n. INTERS (IMAGE b (0..n));
          forall n. INTERS (IMAGE b (0..n)) IN f [branch]
          proof
            INTERS (IMAGE b (0..0)) IN f [base]
            proof
              INTERS {b 0} IN f [sufficient6] by (REWRITE_TAC [INTERS_0; INTERS_INSERT; INTER_UNIV] THEN ASM SET_TAC []), hyp, hyp2;
            qed by ASM_REWRITE_TAC [NUMSEG_CLAUSES; LE_0; IMAGE_CLAUSES], hyp, hyp2, sufficient6;
            now [step]
              let n be num;
              assume INTERS (IMAGE b (0..n)) IN f [hyp3];
              thus INTERS (IMAGE b (0..SUC n)) IN f
              proof
                b (SUC n) IN f /\
                (b (SUC n) SUBSET INTERS (IMAGE b (0..n)) \/
                 INTERS (IMAGE b (0..n)) SUBSET b (SUC n)) [sufficient10] by ASM SET_TAC [], hyp, hyp2, hyp3;
                b (SUC n) IN f /\
                INTERS (IMAGE b (0..n)) IN f /\
                (b (SUC n) INTER INTERS (IMAGE b (0..n)) = b (SUC n) \/
                 b (SUC n) INTER INTERS (IMAGE b (0..n)) = INTERS (IMAGE b (0..n))) [sufficient9] by ASM_REWRITE_TAC
                  [SET_RULE `a INTER b = a <=> a SUBSET b`;
                  SET_RULE `a INTER b = b <=> b SUBSET a`], hyp, hyp2, hyp3, sufficient10;
                b (SUC n) INTER INTERS (IMAGE b (0..n)) IN f [sufficient8] by MATCH_MP_TAC
                  (MESON []
                     `a IN f /\ b IN f /\ (a INTER b = a \/ a INTER b = b)
                      ==> (a INTER b) IN f`), sufficient9;
                INTERS (b (SUC n) INSERT IMAGE b (0..n)) IN f [sufficient7] by REWRITE_TAC [INTERS_0; INTERS_INSERT; INTER_UNIV], sufficient8;
              qed by ASM_REWRITE_TAC [NUMSEG_CLAUSES; LE_0; IMAGE_CLAUSES], hyp, hyp2, hyp3, sufficient7;
            end;
          qed by INDUCT_TAC, base, step;
          forall n. INTERS (IMAGE b (0..SUC n)) SUBSET INTERS (IMAGE b (0..n)) [branch2]
          proof
            let n be num;
          qed by (REWRITE_TAC [NUMSEG_CLAUSES; LE_0] THEN SET_TAC []), hyp, hyp2;
          INTERS {INTERS (IMAGE b (0..n)) | n IN (:num)} = INTERS f [branch3]
          proof
            {a | forall n.
                     n IN (:num) ==> a IN {y | forall x. x IN 0..n ==> y IN b x}} =
            {y | forall x. x IN (:num) ==> y IN b x} [sufficient12] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_UNIV; IN_NUMSEG; LE_0] THEN MESON_TAC [LE_REFL]), hyp, hyp2;
            INTERS {INTERS (IMAGE b (0..n)) | n IN (:num)} =
            INTERS (IMAGE b (:num)) [sufficient11] by REWRITE_TAC [INTERS_GSPEC; INTERS_IMAGE], sufficient12;
          qed by EXPAND_TAC "f", hyp, hyp2, sufficient11;
          (forall n. INTERS (IMAGE b (0..n)) IN f) /\
          (forall n. INTERS (IMAGE b (0..SUC n)) SUBSET INTERS (IMAGE b (0..n))) /\
          INTERS {INTERS (IMAGE b (0..n)) | n IN (:num)} = INTERS f [sufficient5] by REPEAT CONJ_TAC, hyp, hyp2, branch, branch2, branch3;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
      end;
    qed by DISCH_THEN ((o) ASSUME_TAC SYM), hyp, sufficient4;
  end;
  forall f'.
      f = IMAGE f' (:num)
      ==> (exists u.
               (forall n. u n IN f) /\
               (forall n. u (SUC n) SUBSET u n) /\
               INTERS {u n | n IN (:num)} = INTERS f) [sufficient2] by X_GEN_TAC `b:num->A->bool`, hyp, sufficient3;
  (COUNTABLE f /\ ~(f = {}) ==> (exists f'. f = IMAGE f' (:num)))
  ==> (exists u.
           (forall n. u n IN f) /\
           (forall n. u (SUC n) SUBSET u n) /\
           INTERS {u n | n IN (:num)} = INTERS f) [sufficient] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, sufficient2;
qed by MP_TAC (ISPEC `f:(A->bool)->bool` COUNTABLE_AS_IMAGE), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of infinite list and cartesian product types.                 *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_LIST_GEN = Miz3_inline.prove
 (`!s:A->bool. INFINITE(s) ==> {l | !x. MEM x l ==> x IN s} =_c s`,
  ("@binding:Library/card.ml:2326:4:CARD_EQ_LIST_GEN:0", {miz|!(s:A->bool). (INFINITE s ==> {l | forall x. MEM x l ==> x IN s} =_c s)
proof
  let s be A->bool;
  assume INFINITE s [hyp];
  {l | forall x. MEM x l ==> x IN s} <=_c s /\
  s <=_c {l | forall x. MEM x l ==> x IN s} [sufficient]
  proof
    thus {l | forall x. MEM x l ==> x IN s} <=_c s
    proof
      {l | forall x. MEM x l ==> x IN s} <=_c (:num) *_c s /\
      (:num) *_c s <=_c s [sufficient3]
      proof
        thus {l | forall x. MEM x l ==> x IN s} <=_c (:num) *_c s
        proof
          s *_c s <=_c s [first]
          proof
            INFINITE s /\ s <=_c s /\ s <=_c s [sufficient5] by ASM_REWRITE_TAC [CARD_LE_REFL], hyp;
          qed by MATCH_MP_TAC CARD_MUL2_ABSORB_LE, sufficient5;
          s *_c s <=_c s ==> {l | forall x. MEM x l ==> x IN s} <=_c (:num) *_c s [second]
          proof
            now [sufficient9]
              let pair be A->A->A;
              thus (forall p1 p2. p1 IN s /\ p2 IN s ==> (\(a,b). pair a b) (p1,p2) IN s) /\
              (forall p1 p2 p1' p2'.
                   (p1 IN s /\ p2 IN s) /\
                   (p1' IN s /\ p2' IN s) /\
                   (\(a,b). pair a b) (p1,p2) = (\(a,b). pair a b) (p1',p2')
                   ==> p1 = p1' /\ p2 = p2')
              ==> (exists f.
                       (forall x.
                            x IN {l | forall x. MEM x l ==> x IN s}
                            ==> f x IN {(x :num),y | (x :num),y | y IN s}) /\
                       (forall x y.
                            x IN {l | forall x. MEM x l ==> x IN s} /\
                            y IN {l | forall x. MEM x l ==> x IN s} /\
                            f x = f y
                            ==> x = y))
              proof
                (forall p1 p2. p1 IN s /\ p2 IN s ==> pair p1 p2 IN s) /\
                (forall p1 p2 p1' p2'.
                     (p1 IN s /\ p2 IN s) /\
                     (p1' IN s /\ p2' IN s) /\
                     pair p1 p2 = pair p1' p2'
                     ==> p1 = p1' /\ p2 = p2')
                ==> (?(f :(A)list->num#A).
                     (forall x.
                          (forall x'. MEM x' x ==> x' IN s)
                          ==> (exists x' y. y IN s /\ f x = x',y)) /\
                     (forall x y.
                          (forall x'. MEM x' x ==> x' IN s) /\
                          (forall x. MEM x y ==> x IN s) /\
                          f x = f y
                          ==> x = y)) [sufficient10]
                proof
                  assume (forall p1 p2. p1 IN s /\ p2 IN s ==> pair p1 p2 IN s) /\
                  (forall p1 p2 p1' p2'.
                       (p1 IN s /\ p2 IN s) /\
                       (p1' IN s /\ p2' IN s) /\
                       pair p1 p2 = pair p1' p2'
                       ==> p1 = p1' /\ p2 = p2') [hyp2];
                  exists b. b IN s [first2] by ASM_MESON_TAC [INFINITE; FINITE_EMPTY; MEMBER_NOT_EMPTY], hyp, hyp2;
                  now [second2]
                    let b be A;
                    assume b IN s [hyp3];
                    thus (?(f :(A)list->num#A).
                     (forall x.
                          (forall x'. MEM x' x ==> x' IN s)
                          ==> (exists x' y. y IN s /\ f x = x',y)) /\
                     (forall x y.
                          (forall x'. MEM x' x ==> x' IN s) /\
                          (forall x. MEM x y ==> x IN s) /\
                          f x = f y
                          ==> x = y))
                    proof
                      take \l. LENGTH l,ITLIST pair l b;
                      (forall x.
                           (forall x'. MEM x' x ==> x' IN s)
                           ==> (exists x' y. y IN s /\ LENGTH x = x' /\ ITLIST pair x b = y)) /\
                      (forall x y.
                           (forall x'. MEM x' x ==> x' IN s) /\
                           (forall x. MEM x y ==> x IN s) /\
                           LENGTH x = LENGTH y /\
                           ITLIST pair x b = ITLIST pair y b
                           ==> x = y) [sufficient11]
                      proof
                        forall l. (forall x. MEM x l ==> x IN s) ==> ITLIST pair l b IN s [fact]
                        proof
                          (forall x. MEM x [] ==> x IN s) ==> ITLIST pair [] b IN s [base3] by ASM_REWRITE_TAC [MEM; ITLIST], hyp3;
                          now [step3]
                            let h be A;
                            let t be (A)list;
                            assume (forall x. MEM x t ==> x IN s) ==> ITLIST pair t b IN s [hyp14];
                            thus (forall x. MEM x (CONS h t) ==> x IN s)
                            ==> ITLIST pair (CONS h t) b IN s by (ASM_REWRITE_TAC [MEM; ITLIST] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp14;
                          end;
                        qed by LIST_INDUCT_TAC, base3, step3;
                        thus forall x.
                            (forall x'. MEM x' x ==> x' IN s)
                            ==> (exists x' y. y IN s /\ LENGTH x = x' /\ ITLIST pair x b = y) by ASM_MESON_TAC [], hyp, hyp2, hyp3, fact;
                        thus forall x y.
                            (forall x'. MEM x' x ==> x' IN s) /\
                            (forall x. MEM x y ==> x IN s) /\
                            LENGTH x = LENGTH y /\
                            ITLIST pair x b = ITLIST pair y b
                            ==> x = y
                        proof
                          forall x.
                              (forall x'. MEM x' x ==> x' IN s) /\
                              (forall x. MEM x ([] :(A)list) ==> x IN s) /\
                              LENGTH x = LENGTH ([] :(A)list) /\
                              ITLIST pair x b = ITLIST pair ([] :(A)list) b
                              ==> x = ([] :(A)list) [base] by SIMP_TAC [LENGTH_EQ_NIL; LENGTH];
                          now [step]
                            let h be A;
                            let t be (A)list;
                            assume forall x.
                                (forall x'. MEM x' x ==> x' IN s) /\
                                (forall x. MEM x t ==> x IN s) /\
                                LENGTH x = LENGTH t /\
                                ITLIST pair x b = ITLIST pair t b
                                ==> x = t [hyp4];
                            thus forall x.
                                (forall x'. MEM x' x ==> x' IN s) /\
                                (forall x. MEM x (CONS h t) ==> x IN s) /\
                                LENGTH x = LENGTH (CONS h t) /\
                                ITLIST pair x b = ITLIST pair (CONS h t) b
                                ==> x = CONS h t
                            proof
                              (forall x. MEM x ([] :(A)list) ==> x IN s) /\
                              (forall x. MEM x (CONS h t) ==> x IN s) /\
                              LENGTH ([] :(A)list) = SUC (LENGTH t) /\
                              ITLIST pair ([] :(A)list) b = ITLIST pair (CONS h t) b
                              ==> ([] :(A)list) = CONS h t [base2] by REWRITE_TAC [LENGTH; NOT_SUC];
                              now [step2]
                                let h' be A;
                                let t' be (A)list;
                                assume (forall x. MEM x t' ==> x IN s) /\
                                (forall x. MEM x (CONS h t) ==> x IN s) /\
                                LENGTH t' = SUC (LENGTH t) /\
                                ITLIST pair t' b = ITLIST pair (CONS h t) b
                                ==> t' = CONS h t [hyp5];
                                thus (forall x. MEM x (CONS h' t') ==> x IN s) /\
                                (forall x. MEM x (CONS h t) ==> x IN s) /\
                                LENGTH (CONS h' t') = SUC (LENGTH t) /\
                                ITLIST pair (CONS h' t') b = ITLIST pair (CONS h t) b
                                ==> CONS h' t' = CONS h t
                                proof
                                  now [first3]
                                    assume forall x. x = h' \/ MEM x t' ==> x IN s [hyp6];
                                    assume forall x. x = h \/ MEM x t ==> x IN s [hyp7];
                                    assume LENGTH t' = LENGTH t [hyp8];
                                    assume pair h' (ITLIST pair t' b) = pair h (ITLIST pair t b) [hyp9];
                                    thus h' = h by ASM_MESON_TAC [], hyp, hyp2, hyp3, fact, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                                  end;
                                  now [second3]
                                    assume forall x. x = h' \/ MEM x t' ==> x IN s [hyp10];
                                    assume forall x. x = h \/ MEM x t ==> x IN s [hyp11];
                                    assume LENGTH t' = LENGTH t [hyp12];
                                    assume pair h' (ITLIST pair t' b) = pair h (ITLIST pair t b) [hyp13];
                                    thus t' = t
                                    proof
                                      (forall x. MEM x t' ==> x IN s) /\
                                      (forall x. MEM x t ==> x IN s) /\
                                      LENGTH t' = LENGTH t /\
                                      ITLIST pair t' b = ITLIST pair t b [sufficient16] by ASM_MESON_TAC [], hyp, hyp2, hyp3, fact, hyp5, hyp10, hyp11, hyp12, hyp13;
                                    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, fact, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, sufficient16;
                                  end;
                                  (forall x. x = h' \/ MEM x t' ==> x IN s) /\
                                  (forall x. x = h \/ MEM x t ==> x IN s) /\
                                  LENGTH t' = LENGTH t /\
                                  pair h' (ITLIST pair t' b) = pair h (ITLIST pair t b)
                                  ==> h' = h /\ t' = t [sufficient15] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, fact, hyp4, hyp5, first3, second3;
                                  (forall x. MEM x (CONS h' t') ==> x IN s) /\
                                  (forall x. MEM x (CONS h t) ==> x IN s) /\
                                  SUC (LENGTH t') = SUC (LENGTH t) /\
                                  ITLIST pair (CONS h' t') b = ITLIST pair (CONS h t) b
                                  ==> CONS h' t' = CONS h t [sufficient14] by REWRITE_TAC [ITLIST; SUC_INJ; MEM; CONS_11], sufficient15;
                                qed by REWRITE_TAC [LENGTH; NOT_SUC], sufficient14;
                              end;
                              forall x.
                                  (forall x'. MEM x' x ==> x' IN s) /\
                                  (forall x. MEM x (CONS h t) ==> x IN s) /\
                                  LENGTH x = SUC (LENGTH t) /\
                                  ITLIST pair x b = ITLIST pair (CONS h t) b
                                  ==> x = CONS h t [sufficient13] by LIST_INDUCT_TAC, base2, step2;
                            qed by SIMP_TAC [LENGTH_EQ_NIL; LENGTH], hyp, hyp2, hyp3, fact, hyp4, sufficient13;
                          end;
                          forall y x.
                              (forall x'. MEM x' x ==> x' IN s) /\
                              (forall x. MEM x y ==> x IN s) /\
                              LENGTH x = LENGTH y /\
                              ITLIST pair x b = ITLIST pair y b
                              ==> x = y [sufficient12] by LIST_INDUCT_TAC, base, step;
                        qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient12;
                      end;
                    qed by REWRITE_TAC [PAIR_EQ; RIGHT_EXISTS_AND_THM; GSYM EXISTS_REFL], sufficient11;
                  end;
                qed by SUBGOAL_THEN `?b:A. b IN s` CHOOSE_TAC, hyp, hyp2, first2, second2;
              qed by REWRITE_TAC [IN_ELIM_THM], sufficient10;
            end;
            forall f.
                (forall p1 p2. p1 IN s /\ p2 IN s ==> (\(a,b). f a b) (p1,p2) IN s) /\
                (forall p1 p2 p1' p2'.
                     (p1 IN s /\ p2 IN s) /\
                     (p1' IN s /\ p2' IN s) /\
                     (\(a,b). f a b) (p1,p2) = (\(a,b). f a b) (p1',p2')
                     ==> p1 = p1' /\ p2 = p2')
                ==> (exists f.
                         (forall x.
                              x IN {l | forall x. MEM x l ==> x IN s}
                              ==> f x IN {(x :num),y | (x :num),y | y IN s}) /\
                         (forall x y.
                              x IN {l | forall x. MEM x l ==> x IN s} /\
                              y IN {l | forall x. MEM x l ==> x IN s} /\
                              f x = f y
                              ==> x = y)) [sufficient8] by X_GEN_TAC `pair:A->A->A`, hyp, sufficient9;
            forall f.
                (forall p1 p2. p1 IN s /\ p2 IN s ==> f (p1,p2) IN s) /\
                (forall p1 p2 p1' p2'.
                     (p1 IN s /\ p2 IN s) /\
                     (p1' IN s /\ p2' IN s) /\
                     f (p1,p2) = f (p1',p2')
                     ==> p1 = p1' /\ p2 = p2')
                ==> (exists f.
                         (forall x.
                              x IN {l | forall x. MEM x l ==> x IN s}
                              ==> f x IN {(x :num),y | (x :num),y | y IN s}) /\
                         (forall x y.
                              x IN {l | forall x. MEM x l ==> x IN s} /\
                              y IN {l | forall x. MEM x l ==> x IN s} /\
                              f x = f y
                              ==> x = y)) [sufficient7] by GEN_REWRITE_TAC I [FORALL_CURRY], hyp, sufficient8;
            (exists f.
                 (forall p1 p2. p1 IN s /\ p2 IN s ==> f (p1,p2) IN s) /\
                 (forall p1 p2 p1' p2'.
                      (p1 IN s /\ p2 IN s) /\
                      (p1' IN s /\ p2' IN s) /\
                      f (p1,p2) = f (p1',p2')
                      ==> p1 = p1' /\ p2 = p2'))
            ==> (exists f.
                     (forall x.
                          x IN {l | forall x. MEM x l ==> x IN s}
                          ==> f x IN {x,y | x IN (:num) /\ y IN s}) /\
                     (forall x y.
                          x IN {l | forall x. MEM x l ==> x IN s} /\
                          y IN {l | forall x. MEM x l ==> x IN s} /\
                          f x = f y
                          ==> x = y)) [sufficient6] by REWRITE_TAC [IN_UNIV; LEFT_IMP_EXISTS_THM], sufficient7;
          qed by REWRITE_TAC [le_c; mul_c; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ], sufficient6;
        qed by SUBGOAL_THEN `s *_c s <=_c (s:A->bool)` MP_TAC, hyp, first, second;
        thus (:num) *_c s <=_c s
        proof
          INFINITE s /\ (:num) <=_c s /\ s <=_c s [sufficient4] by ASM_REWRITE_TAC [GSYM INFINITE_CARD_LE; CARD_LE_REFL], hyp;
        qed by MATCH_MP_TAC CARD_MUL2_ABSORB_LE, sufficient4;
      end;
    qed by TRANS_TAC CARD_LE_TRANS `(:num) *_c (s:A->bool)`, hyp, sufficient3;
    thus s <=_c {l | forall x. MEM x l ==> x IN s}
    proof
      exists f.
          (forall x. x IN s ==> f x IN {l | forall x. MEM x l ==> x IN s}) /\
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient2]
      proof
        take (\(x :A). [x]);
      qed by SIMP_TAC [CONS_11; IN_ELIM_THM; MEM];
    qed by REWRITE_TAC [le_c; IN_UNIV], sufficient2;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_LIST = Miz3_inline.prove
 (`INFINITE(:A) ==> (:A list) =_c (:A)`,
  ("@binding:Library/card.ml:2360:4:CARD_EQ_LIST:0", {miz|INFINITE (:A) ==> (:(A)list) =_c (:A) by (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_LIST_GEN)) THEN REWRITE_TAC [IN_UNIV; SET_RULE `{x | T} = UNIV`]);
|miz}));;

let CARD_EQ_CART = Miz3_inline.prove
 (`INFINITE(:A) ==> (:A^N) =_c (:A)`,
  ("@binding:Library/card.ml:2365:4:CARD_EQ_CART:0", {miz|INFINITE (:A) ==> (:A^N) =_c (:A)
proof
  assume INFINITE (:A) [hyp];
  (:A^N) <=_c (:A) /\ (:A) <=_c (:A^N) [sufficient]
  proof
    thus (:A^N) <=_c (:A)
    proof
      exists g.
          forall x. x IN (:A^N) ==> (exists y. y IN (:(A)list) /\ g y = x) [sufficient5]
      proof
        take \l. ((lambda i. EL i l) :A^N);
        (!(x :A^N).
         exists y. forall i. 1 <= i /\ i <= dimindex (:N) ==> EL i y = x$i) [sufficient6]
        proof
          let x be A^N;
          forall n f. (?(l :(A)list). forall i. i < n ==> EL i l = f i) [first]
          proof
            forall f. (?(l :(A)list). forall i. i < 0 ==> EL i l = f i) [base] by REWRITE_TAC [CONJUNCT1 LT];
            now [step]
              let n be num;
              assume forall f. (?(l :(A)list). forall i. i < n ==> EL i l = f i) [hyp2];
              thus forall f. (?(l :(A)list). forall i. i < SUC n ==> EL i l = f i)
              proof
                let f be num->A;
                exists l. forall i. i < n ==> EL i l = (\i. f (SUC i)) i [fact] by SPEC `\i. (f:num->A)(SUC i)`, hyp2;
                forall l.
                    (forall i. i < n ==> EL i l = f (SUC i))
                    ==> (exists l. forall i. i < SUC n ==> EL i l = f i) [sufficient8]
                proof
                  let l be (A)list;
                  assume forall i. i < n ==> EL i l = f (SUC i) [hyp3];
                  take CONS (f 0) l;
                  0 < SUC n ==> EL 0 (CONS (f 0) l) = f 0 [base2] by ASM_SIMP_TAC [EL; HD; TL; LT_SUC];
                  now [step2]
                    let i be num;
                    thus SUC i < SUC n ==> EL (SUC i) (CONS (f 0) l) = f (SUC i) by ASM_SIMP_TAC [EL; HD; TL; LT_SUC], hyp3;
                  end;
                qed by INDUCT_TAC, base2, step2;
                (exists l. forall i. i < n ==> EL i l = (\i. f (SUC i)) i)
                ==> (exists l. forall i. i < SUC n ==> EL i l = f i) [sufficient7] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient8;
              qed by MATCH_MP_TAC, sufficient7, fact;
            end;
          qed by INDUCT_TAC, base, step;
          (forall n f. (?(l :(A)list). forall i. i < n ==> EL i l = f i))
          ==> (exists y. forall i. 1 <= i /\ i <= dimindex (:N) ==> EL i y = x$i) [second]
          proof
            (exists l. forall i. i < dimindex (:N) + 1 ==> EL i l = (\i. x$i) i)
            ==> (exists y. forall i. 1 <= i /\ i <= dimindex (:N) ==> EL i y = x$i) [sufficient9] by (REWRITE_TAC
              [LEFT_IMP_EXISTS_THM; ARITH_RULE `i < n + 1 <=> i <= n`] THEN MESON_TAC []), hyp;
          qed by DISCH_THEN
            ((o) MP_TAC
               (SPECL [`dimindex(:N)+1`; `\i. (x:A^N)$i`])), hyp, sufficient9;
        qed by SUBGOAL_THEN `!n f. ?l. !i. i < n ==> EL i l:A = f i` MP_TAC, hyp, first, second;
      qed by ASM_SIMP_TAC [CART_EQ; IN_UNIV; LAMBDA_BETA], hyp, sufficient6;
      (:A^N) <=_c (:(A)list) [sufficient4] by REWRITE_TAC [LE_C], sufficient5;
      (:A^N) <=_c (:(A)list) /\ (:(A)list) <=_c (:A) [sufficient3] by ASM_SIMP_TAC [CARD_EQ_LIST; CARD_EQ_IMP_LE], hyp, sufficient4;
    qed by TRANS_TAC CARD_LE_TRANS `(:A list)`, hyp, sufficient3;
    thus (:A) <=_c (:A^N)
    proof
      (?(f :A->A^N). forall x y. f x = f y ==> x = y) [sufficient2]
      proof
        take \x. ((lambda i. x) :A^N);
      qed by (SIMP_TAC [CART_EQ; LAMBDA_BETA] THEN MESON_TAC [LE_REFL; DIMINDEX_GE_1]), hyp;
    qed by REWRITE_TAC [le_c; IN_UNIV], sufficient2;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of the reals. This is done in a rather laborious way to avoid *)
(* any dependence on the theories of analysis.                               *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_REAL = Miz3_inline.prove
 (`(:real) =_c (:num->bool)`,
  ("@binding:Library/card.ml:2392:4:CARD_EQ_REAL:0", {miz|(:real) =_c (:num->bool) [1]
proof
  !x.
      ?p1 p2.
          p2 IN {x | real_le (real_of_num 0) x} /\
          (\(n,x). real_mul (real_pow (real_neg (real_of_num 1)) n) x)
          (p1,p2) =
          x [2]
  proof
    let x be real;
    real_le (real_of_num 0) (real_abs x) /\
    real_mul (real_pow (real_neg (real_of_num 1)) 0) (real_abs x) = x \/
    real_le (real_of_num 0) (real_abs x) /\
    real_mul (real_pow (real_neg (real_of_num 1)) 1) (real_abs x) = x [3]
      by REAL_ARITH_TAC;
    real_abs x IN {x | real_le (real_of_num 0) x} /\
    real_mul (real_pow (real_neg (real_of_num 1)) 0) (real_abs x) = x \/
    real_abs x IN {x | real_le (real_of_num 0) x} /\
    real_mul (real_pow (real_neg (real_of_num 1)) 1) (real_abs x) = x [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),3;
    ?p2.
    p2 IN {x | real_le (real_of_num 0) x} /\
    real_mul (real_pow (real_neg (real_of_num 1)) 0) p2 = x \/
    p2 IN {x | real_le (real_of_num 0) x} /\
    real_mul (real_pow (real_neg (real_of_num 1)) 1) p2 = x [5]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "abs x")),4;
    (?p2.
    p2 IN {x | real_le (real_of_num 0) x} /\
    (\(n,x). real_mul (real_pow (real_neg (real_of_num 1)) n) x) (0,p2) = x) \/
    (?p2.
    p2 IN {x | real_le (real_of_num 0) x} /\
    (\(n,x). real_mul (real_pow (real_neg (real_of_num 1)) n) x) (1,p2) = x) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_EXISTS_THM]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MESON [] (parse_term "P 0 \\/ P 1 ==> ?n. P n"))),6;
  ?(g :num#real->real).
      !x.
          ?p1 p2.
              p2 IN {x | real_le (real_of_num 0) x} /\
              (g :num#real->real) (p1,p2) = x [7]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\(n,x:real). --(&1) pow n * x")),2;
  (:real) <=_c (:num) *_c {x | real_le (real_of_num 0) x} [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_C; mul_c; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNIV]),7;
  !unpair pair.
      (!(p :num#num). unpair (pair p :num) = p)
      ==> (?f.
               !x y.
                   x IN {x | real_le (real_of_num 0) x} /\
                   y IN {x | real_le (real_of_num 0) x} /\
                   (f x :num->bool) = f y
                   ==> x = y) [9]
  proof
    let unpair be num->num#num;
    let pair be num#num->num;
    (!p. unpair (pair p) = p)
    ==> (?f.
    !x y.
       x IN {x | real_le (real_of_num 0) x} /\
       y IN {x | real_le (real_of_num 0) x} /\
       (f x :num->bool) = f y
       ==> x = y) [10]
    proof
      assume !p. unpair (pair p) = p [11];
      !x y.
          (real_le (real_of_num 0) x /\
           real_le (real_of_num 0) y /\
           (!x'.
                real_le (real_mul (real_of_num (FST (unpair x'))) x)
                (real_of_num (SND (unpair x'))) =
                real_le (real_mul (real_of_num (FST (unpair x'))) y)
                (real_of_num (SND (unpair x'))))
           ==> x = y) =
          (real_le (real_of_num 0) y /\
           real_le (real_of_num 0) x /\
           (!x'.
                real_le (real_mul (real_of_num (FST (unpair x'))) y)
                (real_of_num (SND (unpair x'))) =
                real_le (real_mul (real_of_num (FST (unpair x'))) x)
                (real_of_num (SND (unpair x'))))
           ==> y = x) [12]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EQ_SYM_EQ; CONJ_ACI]),11;
      !x y.
          real_lt x y
          ==> real_le (real_of_num 0) x /\
              real_le (real_of_num 0) y /\
              (!x'.
                   real_le (real_mul (real_of_num (FST (unpair x'))) x)
                   (real_of_num (SND (unpair x'))) =
                   real_le (real_mul (real_of_num (FST (unpair x'))) y)
                   (real_of_num (SND (unpair x'))))
          ==> x = y [13]
      proof
        let x y be real;
        (!x'.
             real_le (real_mul (real_of_num (FST (unpair x'))) x)
             (real_of_num (SND (unpair x'))) =
             real_le (real_mul (real_of_num (FST (unpair x'))) y)
             (real_of_num (SND (unpair x'))))
        ==> real_le (real_of_num 0) y
        ==> real_le (real_of_num 0) x
        ==> real_lt x y
        ==> x = y [14]
        proof
          assume !x'.
                     real_le
                     (real_mul (real_of_num (FST (unpair x'))) x)
                     (real_of_num (SND (unpair x'))) =
                     real_le
                     (real_mul (real_of_num (FST (unpair x'))) y)
                     (real_of_num (SND (unpair x'))) [15];
          assume real_le (real_of_num 0) y [16];
          assume real_le (real_of_num 0) x [17];
          assume real_lt x y [18];
          !p.
              real_lt (real_of_num 2)
              (real_mul (real_of_num p) (real_sub y x))
              ==> (?q.
                       ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num q) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num q))) [19]
          proof
            let p be num;
            real_lt (real_of_num 2)
            (real_mul (real_of_num p) (real_sub y x))
            ==> (?q.
                     ~(real_le (real_mul (real_of_num p) x)
                       (real_of_num q) =
                       real_le (real_mul (real_of_num p) y)
                       (real_of_num q))) [20]
            proof
              assume real_lt (real_of_num 2)
                     (real_mul (real_of_num p) (real_sub y x)) [21];
              !q.
                  (real_lt (real_mul (real_of_num p) x) (real_of_num q) /\
                   (!m.
                        m < q
                        ==> ~real_lt (real_mul (real_of_num p) x)
                             (real_of_num m))
                   ==> ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num q) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num q)))
                  ==> real_lt (real_mul (real_of_num p) x)
                      (real_of_num (SUC q)) /\
                      (!m.
                           m < SUC q
                           ==> ~real_lt (real_mul (real_of_num p) x)
                                (real_of_num m))
                  ==> ~(real_le (real_mul (real_of_num p) x)
                        (real_of_num (SUC q)) =
                        real_le (real_mul (real_of_num p) y)
                        (real_of_num (SUC q))) [22]
              proof
                let q be num;
                (!m.
                     m < SUC q
                     ==> ~real_lt (real_mul (real_of_num p) x)
                          (real_of_num m))
                ==> real_lt (real_mul (real_of_num p) x)
                    (real_add (real_of_num q) (real_of_num 1))
                ==> ~(real_le (real_mul (real_of_num p) x)
                      (real_add (real_of_num q) (real_of_num 1)) =
                      real_le (real_mul (real_of_num p) y)
                      (real_add (real_of_num q) (real_of_num 1))) [23]
                proof
                  assume !m.
                             m < SUC q
                             ==> ~real_lt (real_mul (real_of_num p) x)
                                  (real_of_num m) [24];
                  assume real_lt (real_mul (real_of_num p) x)
                         (real_add (real_of_num q) (real_of_num 1)) [25];
                  ~real_lt (real_mul (real_of_num p) x) (real_of_num q)
                  ==> ~(real_le (real_mul (real_of_num p) x)
                        (real_add (real_of_num q) (real_of_num 1)) =
                        real_le (real_mul (real_of_num p) y)
                        (real_add (real_of_num q) (real_of_num 1))) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),11,18,17,16,21,25;
                  (q < SUC q
                   ==> ~real_lt (real_mul (real_of_num p) x)
                        (real_of_num q))
                  ==> ~(real_le (real_mul (real_of_num p) x)
                        (real_add (real_of_num q) (real_of_num 1)) =
                        real_le (real_mul (real_of_num p) y)
                        (real_add (real_of_num q) (real_of_num 1))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT]),11,18,17,16,21,25,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q:num")))),11,18,17,16,21,25,24,27;
                real_lt (real_mul (real_of_num p) x)
                (real_add (real_of_num q) (real_of_num 1)) /\
                (!m.
                     m < SUC q
                     ==> ~real_lt (real_mul (real_of_num p) x)
                          (real_of_num m))
                ==> ~(real_le (real_mul (real_of_num p) x)
                      (real_add (real_of_num q) (real_of_num 1)) =
                      real_le (real_mul (real_of_num p) y)
                      (real_add (real_of_num q) (real_of_num 1))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),11,18,17,16,21,23;
                (real_lt (real_mul (real_of_num p) x) (real_of_num q) /\
                 (!m.
                      m < q
                      ==> ~real_lt (real_mul (real_of_num p) x)
                           (real_of_num m))
                 ==> ~(real_le (real_mul (real_of_num p) x)
                       (real_of_num q) =
                       real_le (real_mul (real_of_num p) y)
                       (real_of_num q)))
                ==> real_lt (real_mul (real_of_num p) x)
                    (real_add (real_of_num q) (real_of_num 1)) /\
                    (!m.
                         m < SUC q
                         ==> ~real_lt (real_mul (real_of_num p) x)
                              (real_of_num m))
                ==> ~(real_le (real_mul (real_of_num p) x)
                      (real_add (real_of_num q) (real_of_num 1)) =
                      real_le (real_mul (real_of_num p) y)
                      (real_add (real_of_num q) (real_of_num 1))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),11,18,17,16,21,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC]),11,18,17,16,21,29;
              !n.
                  (real_lt (real_mul (real_of_num p) x) (real_of_num n) /\
                   (!m.
                        m < n
                        ==> ~real_lt (real_mul (real_of_num p) x)
                             (real_of_num m))
                   ==> ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num n) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num n)))
                  ==> real_lt (real_mul (real_of_num p) x)
                      (real_of_num (SUC n)) /\
                      (!m.
                           m < SUC n
                           ==> ~real_lt (real_mul (real_of_num p) x)
                                (real_of_num m))
                  ==> ~(real_le (real_mul (real_of_num p) x)
                        (real_of_num (SUC n)) =
                        real_le (real_mul (real_of_num p) y)
                        (real_of_num (SUC n))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),11,18,17,16,21,22;
              (real_lt (real_mul (real_of_num p) x) (real_of_num 0) /\
               (!m.
                    m < 0
                    ==> ~real_lt (real_mul (real_of_num p) x)
                         (real_of_num m))
               ==> ~(real_le (real_mul (real_of_num p) x)
                     (real_of_num 0) =
                     real_le (real_mul (real_of_num p) y)
                     (real_of_num 0))) /\
              (!n.
                   (real_lt (real_mul (real_of_num p) x)
                    (real_of_num n) /\
                    (!m.
                         m < n
                         ==> ~real_lt (real_mul (real_of_num p) x)
                              (real_of_num m))
                    ==> ~(real_le (real_mul (real_of_num p) x)
                          (real_of_num n) =
                          real_le (real_mul (real_of_num p) y)
                          (real_of_num n)))
                   ==> real_lt (real_mul (real_of_num p) x)
                       (real_of_num (SUC n)) /\
                       (!m.
                            m < SUC n
                            ==> ~real_lt (real_mul (real_of_num p) x)
                                 (real_of_num m))
                   ==> ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num (SUC n)) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num (SUC n)))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_MUL;
  REAL_POS;
  REAL_ARITH (parse_term "x:real < &0 <=> ~(&0 <= x)")]),11,18,17,16,21,30;
              !n.
                  real_lt (real_mul (real_of_num p) x) (real_of_num n) /\
                  (!m.
                       m < n
                       ==> ~real_lt (real_mul (real_of_num p) x)
                            (real_of_num m))
                  ==> ~(real_le (real_mul (real_of_num p) x)
                        (real_of_num n) =
                        real_le (real_mul (real_of_num p) y)
                        (real_of_num n)) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),11,18,17,16,21,31;
              (?n.
                   real_lt (real_mul (real_of_num p) x) (real_of_num n) /\
                   (!m.
                        m < n
                        ==> ~real_lt (real_mul (real_of_num p) x)
                             (real_of_num m)))
              ==> (?q.
                       ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num q) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num q))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),11,18,17,16,21,32;
              (?n.
                   real_lt (real_mul (real_of_num p) x) (real_of_num n))
              ==> (?q.
                       ~(real_le (real_mul (real_of_num p) x)
                         (real_of_num q) =
                         real_le (real_mul (real_of_num p) y)
                         (real_of_num q))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),11,18,17,16,21,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "&p * x:real") REAL_ARCH_LT)),11,18,17,16,21,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),11,18,17,16,20;
          !n.
              real_lt (real_of_num 2)
              (real_mul (real_of_num n) (real_sub y x))
              ==> (?q.
                       ~(real_le (real_mul (real_of_num n) x)
                         (real_of_num q) =
                         real_le (real_mul (real_of_num n) y)
                         (real_of_num q))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),11,18,17,16,19;
          (?n.
               real_lt (real_of_num 2)
               (real_mul (real_of_num n) (real_sub y x)))
          ==> (?p q.
                   ~(real_le (real_mul (real_of_num p) x)
                     (real_of_num q) =
                     real_le (real_mul (real_of_num p) y)
                     (real_of_num q))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),11,18,17,16,35;
          (!y'.
               ?n. real_lt y' (real_mul (real_of_num n) (real_sub y x)))
          ==> (?p q.
                   ~(real_le (real_mul (real_of_num p) x)
                     (real_of_num q) =
                     real_le (real_mul (real_of_num p) y)
                     (real_of_num q))) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&2")))),11,18,17,16,36;
          (real_lt (real_of_num 0) (real_sub y x)
           ==> (!y'.
                    ?n.
                        real_lt y'
                        (real_mul (real_of_num n) (real_sub y x))))
          ==> ~(!p q.
                    real_le (real_mul (real_of_num p) x)
                    (real_of_num q) =
                    real_le (real_mul (real_of_num p) y)
                    (real_of_num q)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; NOT_FORALL_THM]),11,18,17,16,37;
          ~(!p q.
                real_le (real_mul (real_of_num p) x) (real_of_num q) =
                real_le (real_mul (real_of_num p) y) (real_of_num q)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "y - x:real") REAL_ARCH)),11,18,17,16,38;
          (!p q.
               real_le (real_mul (real_of_num p) x) (real_of_num q) =
               real_le (real_mul (real_of_num p) y) (real_of_num q))
          ==> x = y [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),11,18,17,16,39;
          (!p q.
               real_le
               (real_mul (real_of_num (FST (unpair (pair (p,q))))) x)
               (real_of_num (SND (unpair (pair (p,q))))) =
               real_le
               (real_mul (real_of_num (FST (unpair (pair (p,q))))) y)
               (real_of_num (SND (unpair (pair (p,q))))))
          ==> x = y [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,18,17,16,40;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (GENL [parse_term "p:num"; parse_term "q:num"]))
     (SPEC (parse_term "(pair:num#num->num) (p,q)")))),11,18,17,16,15,41;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),11,14;
      (!x y.
           (real_le (real_of_num 0) x /\
            real_le (real_of_num 0) y /\
            (!x'.
                 real_le (real_mul (real_of_num (FST (unpair x'))) x)
                 (real_of_num (SND (unpair x'))) =
                 real_le (real_mul (real_of_num (FST (unpair x'))) y)
                 (real_of_num (SND (unpair x'))))
            ==> x = y) =
           (real_le (real_of_num 0) y /\
            real_le (real_of_num 0) x /\
            (!x'.
                 real_le (real_mul (real_of_num (FST (unpair x'))) y)
                 (real_of_num (SND (unpair x'))) =
                 real_le (real_mul (real_of_num (FST (unpair x'))) x)
                 (real_of_num (SND (unpair x'))))
            ==> y = x)) /\
      (!x y.
           real_lt x y
           ==> real_le (real_of_num 0) x /\
               real_le (real_of_num 0) y /\
               (!x'.
                    real_le
                    (real_mul (real_of_num (FST (unpair x'))) x)
                    (real_of_num (SND (unpair x'))) =
                    real_le
                    (real_mul (real_of_num (FST (unpair x'))) y)
                    (real_of_num (SND (unpair x'))))
           ==> x = y) [42]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),11,12,13;
      (!x.
           x IN {x | real_le (real_of_num 0) x} /\
           x IN {x | real_le (real_of_num 0) x} /\
           (\x n.
                real_le (real_mul (real_of_num (FST (unpair n))) x)
                (real_of_num (SND (unpair n))))
           x =
           (\x n.
                real_le (real_mul (real_of_num (FST (unpair n))) x)
                (real_of_num (SND (unpair n))))
           x
           ==> x = x) /\
      (!x y.
           (x IN {x | real_le (real_of_num 0) x} /\
            y IN {x | real_le (real_of_num 0) x} /\
            (\x n.
                 real_le (real_mul (real_of_num (FST (unpair n))) x)
                 (real_of_num (SND (unpair n))))
            x =
            (\x n.
                 real_le (real_mul (real_of_num (FST (unpair n))) x)
                 (real_of_num (SND (unpair n))))
            y
            ==> x = y) =
           (y IN {x | real_le (real_of_num 0) x} /\
            x IN {x | real_le (real_of_num 0) x} /\
            (\x n.
                 real_le (real_mul (real_of_num (FST (unpair n))) x)
                 (real_of_num (SND (unpair n))))
            y =
            (\x n.
                 real_le (real_mul (real_of_num (FST (unpair n))) x)
                 (real_of_num (SND (unpair n))))
            x
            ==> y = x)) /\
      (!x y.
           real_lt x y
           ==> x IN {x | real_le (real_of_num 0) x} /\
               y IN {x | real_le (real_of_num 0) x} /\
               (\x n.
                    real_le (real_mul (real_of_num (FST (unpair n))) x)
                    (real_of_num (SND (unpair n))))
               x =
               (\x n.
                    real_le (real_mul (real_of_num (FST (unpair n))) x)
                    (real_of_num (SND (unpair n))))
               y
           ==> x = y) [43]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; FUN_EQ_THM])),11,42;
      !x y.
          x IN {x | real_le (real_of_num 0) x} /\
          y IN {x | real_le (real_of_num 0) x} /\
          (\x n.
               real_le (real_mul (real_of_num (FST (unpair n))) x)
               (real_of_num (SND (unpair n))))
          x =
          (\x n.
               real_le (real_mul (real_of_num (FST (unpair n))) x)
               (real_of_num (SND (unpair n))))
          y
          ==> x = y [44]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_WLOG_LT)),11,43;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "\\x:real n:num. &(FST(unpair n)) * x <= &(SND(unpair n))")),11,44;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),10;
  !f g.
      (!(p :num#num). g (f p :num) = p)
      ==> (?f.
               !x y.
                   x IN {x | real_le (real_of_num 0) x} /\
                   y IN {x | real_le (real_of_num 0) x} /\
                   (f x :num->bool) = f y
                   ==> x = y) [45] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "pair:num#num->num"; parse_term "unpair:num->num#num"]),9;
  (?f g. (!(p :num#num). g (f p :num) = p))
  ==> (?f.
           !x y.
               x IN {x | real_le (real_of_num 0) x} /\
               y IN {x | real_le (real_of_num 0) x} /\
               (f x :num->bool) = f y
               ==> x = y) [46]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),45;
  (?f.
       (!(p1 :num).
        (!(p2 :num).
         !p1' p2'. (f (p1,p2) :num) = f (p1',p2') ==> p1,p2 = p1',p2')))
  ==> (?f.
           !x y.
               x IN {x | real_le (real_of_num 0) x} /\
               y IN {x | real_le (real_of_num 0) x} /\
               (f x :num->bool) = f y
               ==> x = y) [47]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FORALL_PAIR_THM; INJECTIVE_LEFT_INVERSE]),46;
  (:num) *_c (:num) <=_c (:num)
  ==> {x | real_le (real_of_num 0) x} <=_c (:num->bool) [48]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; mul_c; IN_UNIV; FORALL_PAIR_THM; IN_ELIM_PAIR_THM]),47;
  (INFINITE (:num) /\ (:num) <=_c (:num)
   ==> (:num) *_c (:num) <=_c (:num))
  ==> {x | real_le (real_of_num 0) x} <=_c (:num->bool) [49]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARD_LE_REFL; num_INFINITE]),48;
  {x | real_le (real_of_num 0) x} <=_c (:num->bool) [50]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPECL [parse_term "(:num)"; parse_term "(:num)"] CARD_MUL_ABSORB_LE)),49;
  (:num) <=_c (:num) /\
  {x | real_le (real_of_num 0) x} <=_c (:num->bool) [51]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARD_LE_REFL]),50;
  (:num) *_c {x | real_le (real_of_num 0) x} <=_c
  (:num) *_c (:num->bool) [52]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_LE_MUL),51;
  (:real) <=_c (:num) *_c {x | real_le (real_of_num 0) x} /\
  (:num) *_c {x | real_le (real_of_num 0) x} <=_c
  (:num) *_c (:num->bool) [53] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,52;
  (:real) <=_c (:num) *_c (:num->bool) [54]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num) *_c {x:real | &0 <= x}")),53;
  (:num) <=_c (:num->bool) /\
  (:num) <=_c (:num->bool) /\
  (:num->bool) <=_c (:num->bool) [55]
    from SIMP_TAC [CANTOR_THM_UNIV; CARD_LT_IMP_LE; CARD_LE_REFL];
  INFINITE (:num->bool) /\
  (:num) <=_c (:num->bool) /\
  (:num->bool) <=_c (:num->bool) [56]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE_CARD_LE]),55;
  (:num) *_c (:num->bool) <=_c (:num->bool) [57]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_MUL2_ABSORB_LE),56;
  (:real) <=_c (:num) *_c (:num->bool) /\
  (:num) *_c (:num->bool) <=_c (:num->bool) [58]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),54,57;
  (:real) <=_c (:num->bool) [59]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num) *_c (:num->bool)")),58;
  !x y.
      (\s.
           sup
           {sum (s INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
      x =
      (\s.
           sup
           {sum (s INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
      y
      ==> x = y [60]
  proof
    let x y be num->bool;
    (!x y x'.
    (!m. m < x' ==> ~ ~((m IN x) = (m IN y))) =
    (!m. m < x' ==> ~ ~((m IN y) = (m IN x)))) /\
    (!x y.
    ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                     (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                     (:num)}) =
    ~(sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                     (:num)} =
    sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                     (:num)})) [61]
      from REWRITE_TAC [EQ_SYM_EQ];
    !x y.
    (?x'. x' IN x /\ ~(x' IN y) /\ (!m. m < x' ==> (m IN x) = (m IN y)))
    ==> ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)}) [62]
    proof
      let x y be num->bool;
      !n.
          (!m. m < n ==> (m IN x) = (m IN y))
          ==> ~(n IN y)
          ==> n IN x
          ==> ~(sup
                {sum (x INTER (0..n))
                 (\i. real_inv (real_pow (real_of_num 3) i)) | 
                n IN
                (:num)} =
                sup
                {sum (y INTER (0..n))
                 (\i. real_inv (real_pow (real_of_num 3) i)) | 
                n IN
                (:num)}) [63]
      proof
        let n be num;
        assume !m. m < n ==> (m IN x) = (m IN y) [64];
        assume ~(n IN y) [65];
        assume n IN x [66];
        ~({sum (y INTER (0..n))
           (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)} =
          {}) [67]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),66,65,64;
        !p.
            real_le
            (sum (y INTER (0..p))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_add
             (sum (y INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n)))) [68]
        proof
          let p be num;
          n <= p
          ==> real_le
              (sum (y INTER (0..p))
              (\i. real_inv (real_pow (real_of_num 3) i)))
              (real_add
               (sum (y INTER (0..n))
               (\i. real_inv (real_pow (real_of_num 3) i)))
              (real_div (real_div (real_of_num 3) (real_of_num 2))
              (real_pow (real_of_num 3) (SUC n)))) [69]
          proof
            assume n <= p [70];
            sum (0..p)
            (\x.
                 if x IN y
                 then real_inv (real_pow (real_of_num 3) x)
                 else (real_of_num 0)) =
            real_add
            (sum (0..n)
            (\x.
                 if x IN y
                 then real_inv (real_pow (real_of_num 3) x)
                 else (real_of_num 0)))
            (sum (n + 1..p)
            (\x.
                 if x IN y
                 then real_inv (real_pow (real_of_num 3) x)
                 else (real_of_num 0))) [71]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SUM_COMBINE_R; LE_0]),66,65,64,70;
            sum ((0..p) INTER y)
            (\i. real_inv (real_pow (real_of_num 3) i)) =
            real_add
            (sum ((0..n) INTER y)
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sum ((n + 1..p) INTER y)
            (\i. real_inv (real_pow (real_of_num 3) i))) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INTER; SUM_RESTRICT_SET]),66,65,64,70,71;
            sum (y INTER (0..p))
            (\i. real_inv (real_pow (real_of_num 3) i)) =
            real_add
            (sum (y INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sum (y INTER (n + 1..p))
            (\i. real_inv (real_pow (real_of_num 3) i))) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INTER_COMM]),66,65,64,70,72;
            real_le
            (sum (y INTER (n + 1..p))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n))) [74]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!s m n. sum (s INTER (m..n)) (\\\\i. inv(&3 pow i)) < &3 / &2 / &3 pow m\"),\n      (thenl_\n         (then_\n            (then_ (then_ (REPEAT GEN_TAC) (MATCH_MP_TAC REAL_LET_TRANS))\n               (EXISTS_TAC (parse_term \"sum (m..n) (\\\\i. inv(&3 pow i))\")))\n            CONJ_TAC)\n         [then_ (MATCH_MP_TAC SUM_SUBSET_SIMPLE)\n            (SIMP_TAC\n               [FINITE_NUMSEG;\n               INTER_SUBSET;\n               REAL_LE_INV_EQ;\n               REAL_POW_LE;\n               REAL_POS]);\n         then_\n           (then_\n              (then_\n                 (then_\n                    (thenl_\n                       (then_ (WF_INDUCT_TAC (parse_term \"n - m:num\"))\n                          (ASM_CASES_TAC (parse_term \"m:num <= n\")))\n                       [thenl_\n                          (then_ (ASM_SIMP_TAC [SUM_CLAUSES_LEFT])\n                             (ASM_CASES_TAC (parse_term \"m + 1 <= n\")))\n                          [then_\n                             (then_\n                                (then_\n                                   (thenl_\n                                      (then_\n                                         (FIRST_X_ASSUM\n                                            ((o) MP_TAC\n                                               (SPECL\n                                                  [parse_term \"n:num\";\n                                                  parse_term \"SUC m\"])))\n                                         ANTS_TAC)\n                                      [ASM_ARITH_TAC;\n                                      REWRITE_TAC [ADD1; REAL_POW_ADD]])\n                                   (MATCH_MP_TAC\n                                      (REAL_ARITH\n                                         (parse_term\n                                            \"a + j:real <= k ==> x < j ==> a + x < k\"))))\n                                (REWRITE_TAC\n                                   [real_div; REAL_INV_MUL; REAL_POW_1]))\n                             REAL_ARITH_TAC;\n                          ALL_TAC];\n                       ALL_TAC])\n                    (RULE_ASSUM_TAC\n                       (REWRITE_RULE [NOT_LE; GSYM NUMSEG_EMPTY])))\n                 (ASM_REWRITE_TAC [SUM_CLAUSES; REAL_ADD_RID]))\n              (REWRITE_TAC\n                 [REAL_ARITH\n                    (parse_term \"inv x < &3 / &2 / x <=> &0 < inv x\")]))\n           (SIMP_TAC\n              [REAL_LT_INV_EQ;\n              REAL_LT_DIV;\n              REAL_POW_LT;\n              REAL_OF_NUM_LT;\n              ARITH])])) in\nSIMP_TAC [ADD1; lemma; REAL_LT_IMP_LE]"),66,65,64,70;
            sum (y INTER (0..p))
            (\i. real_inv (real_pow (real_of_num 3) i)) =
            real_add
            (sum (y INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sum (y INTER (n + 1..p))
            (\i. real_inv (real_pow (real_of_num 3) i))) /\
            real_le
            (sum (y INTER (n + 1..p))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),66,65,64,70,73,74;
            ?d.
                sum (y INTER (0..p))
                (\i. real_inv (real_pow (real_of_num 3) i)) =
                real_add
                (sum (y INTER (0..n))
                (\i. real_inv (real_pow (real_of_num 3) i)))
                d /\
                real_le d
                (real_div (real_div (real_of_num 3) (real_of_num 2))
                (real_pow (real_of_num 3) (SUC n))) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(y INTER (n+1..p)) (\\i. inv (&3 pow i))")),66,65,64,70,75;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "!d. s:real = t + d /\\ d <= e ==> s <= t + e"))),66,65,64,70,76;
          ~(n <= p)
          ==> real_le
              (sum (y INTER (0..p))
              (\i. real_inv (real_pow (real_of_num 3) i)))
              (real_add
               (sum (y INTER (0..n))
               (\i. real_inv (real_pow (real_of_num 3) i)))
              (real_div (real_div (real_of_num 3) (real_of_num 2))
              (real_pow (real_of_num 3) (SUC n)))) [77]
          proof
            assume ~(n <= p) [78];
            p < 0 \/ 0 <= 0 /\ p <= n [79]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),66,65,64,78;
            0..p SUBSET 0..n [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_NUMSEG]),66,65,64,78,79;
            y INTER (0..p) SUBSET y INTER (0..n) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> u INTER s SUBSET u INTER t"))),66,65,64,78,80;
            FINITE (y INTER (0..n)) /\
            y INTER (0..p) SUBSET y INTER (0..n) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [FINITE_INTER; FINITE_NUMSEG]),66,65,64,78,81;
            FINITE (y INTER (0..n)) /\
            y INTER (0..p) SUBSET y INTER (0..n) /\
            (!x.
                 x IN y INTER (0..n) DIFF y INTER (0..p)
                 ==> real_le (real_of_num 0)
                     ((\i. real_inv (real_pow (real_of_num 3) i)) x)) [83]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS])),66,65,64,78,82;
            real_le
            (sum (y INTER (0..p))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sum (y INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i))) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET_SIMPLE),66,65,64,78,83;
            real_le
            (sum (y INTER (0..p))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sum (y INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i))) /\
            real_le (real_of_num 0)
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n))) [85]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_DIV; REAL_POS; REAL_POW_LE]),66,65,64,78,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "y:real <= x /\\ &0 <= d ==> y <= x + d"))),66,65,64,78,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n:num <= p")),66,65,64,69,77;
        !n'.
            real_le
            (sum (y INTER (0..n'))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_add
             (sum (y INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n)))) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),66,65,64,68;
        !x.
            x IN
            {sum (y INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}
            ==> real_le x
                (real_add
                 (sum (y INTER (0..n))
                 (\i. real_inv (real_pow (real_of_num 3) i)))
                (real_div (real_div (real_of_num 3) (real_of_num 2))
                (real_pow (real_of_num 3) (SUC n)))) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC; IN_UNIV]),66,65,64,86;
        ~({sum (y INTER (0..n))
           (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)} =
          {}) /\
        (!x.
             x IN
             {sum (y INTER (0..n))
              (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}
             ==> real_le x
                 (real_add
                  (sum (y INTER (0..n))
                  (\i. real_inv (real_pow (real_of_num 3) i)))
                 (real_div (real_div (real_of_num 3) (real_of_num 2))
                 (real_pow (real_of_num 3) (SUC n))))) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),66,65,64,67,87;
        real_le
        (sup
        {sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
        (real_add
         (sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n)))) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_SUP_LE),66,65,64,88;
        n = 0
        ==> real_lt
            (real_add
             (sum (0..n)
             (\x.
                  if x IN y
                  then real_inv (real_pow (real_of_num 3) x)
                  else (real_of_num 0)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n))))
            (sum (0..n)
            (\x'.
                 if x' IN x
                 then real_inv (real_pow (real_of_num 3) x')
                 else (real_of_num 0))) [90]
        proof
          assume n = 0 [91];
          (!m. m < 0 ==> (m IN x) = (m IN y))
          ==> ~(0 IN y)
          ==> 0 IN x
          ==> real_lt
              (real_add
               (sum (0..0)
               (\x.
                    if x IN y
                    then real_inv (real_pow (real_of_num 3) x)
                    else (real_of_num 0)))
              (real_div (real_div (real_of_num 3) (real_of_num 2))
              (real_pow (real_of_num 3) (SUC 0))))
              (sum (0..0)
              (\x'.
                   if x' IN x
                   then real_inv (real_pow (real_of_num 3) x')
                   else (real_of_num 0))) [92]
          proof
            assume !m. m < 0 ==> (m IN x) = (m IN y) [93];
            assume ~(0 IN y) [94];
            assume 0 IN x [95];
            real_lt
            (real_add (real_of_num 0)
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_mul (real_of_num 3) (real_of_num 1))))
            (real_inv (real_of_num 1)) [96]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),95,94,93;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SUM_SING; NUMSEG_SING; real_pow]),95,94,93,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),66,65,64,91,92;
        ~(n = 0)
        ==> real_lt
            (real_add
             (sum (0..n)
             (\x.
                  if x IN y
                  then real_inv (real_pow (real_of_num 3) x)
                  else (real_of_num 0)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) (SUC n))))
            (sum (0..n)
            (\x'.
                 if x' IN x
                 then real_inv (real_pow (real_of_num 3) x')
                 else (real_of_num 0))) [97]
        proof
          assume ~(n = 0) [98];
          !i.
              0 <= i /\ i <= n - 1
              ==> (\x.
                       if x IN y
                       then real_inv (real_pow (real_of_num 3) x)
                       else (real_of_num 0))
                  i =
                  (\x'.
                       if x' IN x
                       then real_inv (real_pow (real_of_num 3) x')
                       else (real_of_num 0))
                  i [99]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) /\\ m <= n - 1 ==> m < n")])),66,65,64,98;
          sum (0..n - 1)
          (\x.
               if x IN y
               then real_inv (real_pow (real_of_num 3) x)
               else (real_of_num 0)) =
          sum (0..n - 1)
          (\x'.
               if x' IN x
               then real_inv (real_pow (real_of_num 3) x')
               else (real_of_num 0)) [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_NUMSEG),66,65,64,98,99;
          real_lt (real_of_num 0)
          (real_inv (real_pow (real_of_num 3) n)) [101]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),66,65,64,98;
          real_lt
          (real_mul (real_div (real_of_num 1) (real_of_num 2))
          (real_inv (real_pow (real_of_num 3) n)))
          (real_inv (real_pow (real_of_num 3) n)) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 / &2 * x < x <=> &0 < x")]),66,65,64,98,101;
          real_lt
          (real_mul
           (real_mul
            (real_mul (real_of_num 3) (real_inv (real_of_num 2)))
           (real_inv (real_of_num 3)))
          (real_inv (real_pow (real_of_num 3) n)))
          (real_inv (real_pow (real_of_num 3) n)) [103]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),66,65,64,98,102;
          real_lt
          (real_div (real_div (real_of_num 3) (real_of_num 2))
          (real_pow (real_of_num 3) (SUC n)))
          (real_inv (real_pow (real_of_num 3) n)) [104]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_pow; real_div; REAL_INV_MUL; REAL_MUL_ASSOC]),66,65,64,98,103;
          sum (0..n - 1)
          (\x.
               if x IN y
               then real_inv (real_pow (real_of_num 3) x)
               else (real_of_num 0)) =
          sum (0..n - 1)
          (\x'.
               if x' IN x
               then real_inv (real_pow (real_of_num 3) x')
               else (real_of_num 0)) /\
          real_lt
          (real_div (real_div (real_of_num 3) (real_of_num 2))
          (real_pow (real_of_num 3) (SUC n)))
          (real_inv (real_pow (real_of_num 3) n)) [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),66,65,64,98,100,104;
          real_lt
          (real_add
           (sum (0..n - 1)
           (\x.
                if x IN y
                then real_inv (real_pow (real_of_num 3) x)
                else (real_of_num 0)))
          (real_div (real_div (real_of_num 3) (real_of_num 2))
          (real_pow (real_of_num 3) (SUC n))))
          (real_add
           (sum (0..n - 1)
           (\x'.
                if x' IN x
                then real_inv (real_pow (real_of_num 3) x')
                else (real_of_num 0)))
          (real_inv (real_pow (real_of_num 3) n))) [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "s:real = t /\\ d < e ==> s + d < t + e"))),66,65,64,98,105;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES_RIGHT; LE_1; LE_0; REAL_ADD_RID]),66,65,64,98,106;
        real_lt
        (real_add
         (sum (0..n)
         (\x.
              if x IN y
              then real_inv (real_pow (real_of_num 3) x)
              else (real_of_num 0)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n))))
        (sum (0..n)
        (\x'.
             if x' IN x
             then real_inv (real_pow (real_of_num 3) x')
             else (real_of_num 0))) [107]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),66,65,64,90,97;
        real_lt
        (real_add
         (sum ((0..n) INTER y)
         (\i. real_inv (real_pow (real_of_num 3) i)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n))))
        (sum ((0..n) INTER x)
        (\i. real_inv (real_pow (real_of_num 3) i))) [108]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INTER; SUM_RESTRICT_SET]),66,65,64,107;
        real_lt
        (real_add
         (sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n))))
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i))) [109]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [INTER_COMM]),66,65,64,108;
        real_le
        (sup
        {sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
        (real_add
         (sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n)))) /\
        real_lt
        (real_add
         (sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)))
        (real_div (real_div (real_of_num 3) (real_of_num 2))
        (real_pow (real_of_num 3) (SUC n))))
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i))) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),66,65,64,89,109;
        ?y'.
            real_le
            (sup
            {sum (y INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
            y' /\
            real_lt y'
            (sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i))) [111]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum (y INTER (0..n)) (\\i. inv(&3 pow i)) +\n        &3 / &2 / &3 pow (SUC n)")),66,65,64,110;
        real_lt
        (sup
        {sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i))) [112]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),66,65,64,111;
        ~({sum (x INTER (0..n))
           (\i. real_inv (real_pow (real_of_num 3) i)) | n | T} =
          {}) [113]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),66,65,64;
        !n.
            real_le
            (sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (real_div (real_div (real_of_num 3) (real_of_num 2))
            (real_pow (real_of_num 3) 0)) [114]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!s m n. sum (s INTER (m..n)) (\\\\i. inv(&3 pow i)) < &3 / &2 / &3 pow m\"),\n      (thenl_\n         (then_\n            (then_ (then_ (REPEAT GEN_TAC) (MATCH_MP_TAC REAL_LET_TRANS))\n               (EXISTS_TAC (parse_term \"sum (m..n) (\\\\i. inv(&3 pow i))\")))\n            CONJ_TAC)\n         [then_ (MATCH_MP_TAC SUM_SUBSET_SIMPLE)\n            (SIMP_TAC\n               [FINITE_NUMSEG;\n               INTER_SUBSET;\n               REAL_LE_INV_EQ;\n               REAL_POW_LE;\n               REAL_POS]);\n         then_\n           (then_\n              (then_\n                 (then_\n                    (thenl_\n                       (then_ (WF_INDUCT_TAC (parse_term \"n - m:num\"))\n                          (ASM_CASES_TAC (parse_term \"m:num <= n\")))\n                       [thenl_\n                          (then_ (ASM_SIMP_TAC [SUM_CLAUSES_LEFT])\n                             (ASM_CASES_TAC (parse_term \"m + 1 <= n\")))\n                          [then_\n                             (then_\n                                (then_\n                                   (thenl_\n                                      (then_\n                                         (FIRST_X_ASSUM\n                                            ((o) MP_TAC\n                                               (SPECL\n                                                  [parse_term \"n:num\";\n                                                  parse_term \"SUC m\"])))\n                                         ANTS_TAC)\n                                      [ASM_ARITH_TAC;\n                                      REWRITE_TAC [ADD1; REAL_POW_ADD]])\n                                   (MATCH_MP_TAC\n                                      (REAL_ARITH\n                                         (parse_term\n                                            \"a + j:real <= k ==> x < j ==> a + x < k\"))))\n                                (REWRITE_TAC\n                                   [real_div; REAL_INV_MUL; REAL_POW_1]))\n                             REAL_ARITH_TAC;\n                          ALL_TAC];\n                       ALL_TAC])\n                    (RULE_ASSUM_TAC\n                       (REWRITE_RULE [NOT_LE; GSYM NUMSEG_EMPTY])))\n                 (ASM_REWRITE_TAC [SUM_CLAUSES; REAL_ADD_RID]))\n              (REWRITE_TAC\n                 [REAL_ARITH\n                    (parse_term \"inv x < &3 / &2 / x <=> &0 < inv x\")]))\n           (SIMP_TAC\n              [REAL_LT_INV_EQ;\n              REAL_LT_DIV;\n              REAL_POW_LT;\n              REAL_OF_NUM_LT;\n              ARITH])])) in\nSIMP_TAC [lemma; REAL_LT_IMP_LE]"),66,65,64;
        ?b.
            !n.
                real_le
                (sum (x INTER (0..n))
                (\i. real_inv (real_pow (real_of_num 3) i)))
                b [115]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&3 / &2 / &3 pow 0")),66,65,64,114;
        ~({sum (x INTER (0..n))
           (\i. real_inv (real_pow (real_of_num 3) i)) | n | T} =
          {}) /\
        (?b.
             !n.
                 real_le
                 (sum (x INTER (0..n))
                 (\i. real_inv (real_pow (real_of_num 3) i)))
                 b) [116]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),66,65,64,113,115;
        (!n.
             real_le
             (sum (x INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)))
             (sup
             {sum (x INTER (0..n))
              (\i. real_inv (real_pow (real_of_num 3) i)) | n | T})) /\
        (!b.
             (!n.
                  real_le
                  (sum (x INTER (0..n))
                  (\i. real_inv (real_pow (real_of_num 3) i)))
                  b)
             ==> real_le
                 (sup
                 {sum (x INTER (0..n))
                  (\i. real_inv (real_pow (real_of_num 3) i)) | n | T})
                 b)
        ==> real_le
            (sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sup
            {sum (x INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n | T}) [117]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC []),66,65,64;
        (~({sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)) | n | T} =
           {}) /\
         (?b.
              !n.
                  real_le
                  (sum (x INTER (0..n))
                  (\i. real_inv (real_pow (real_of_num 3) i)))
                  b)
         ==> (!n.
                  real_le
                  (sum (x INTER (0..n))
                  (\i. real_inv (real_pow (real_of_num 3) i)))
                  (sup
                  {sum (x INTER (0..n))
                   (\i. real_inv (real_pow (real_of_num 3) i)) | n | T})) /\
             (!b.
                  (!n.
                       real_le
                       (sum (x INTER (0..n))
                       (\i. real_inv (real_pow (real_of_num 3) i)))
                       b)
                  ==> real_le
                      (sup
                      {sum (x INTER (0..n))
                       (\i. real_inv (real_pow (real_of_num 3) i)) | n | T})
                      b))
        ==> real_le
            (sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sup
            {sum (x INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n | T}) [118]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),66,65,64,116,117;
        (~({sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)} =
           {}) /\
         (?b.
              !x'.
                  x' IN
                  {sum (x INTER (0..n))
                   (\i. real_inv (real_pow (real_of_num 3) i)) | 
                  n IN
                  (:num)}
                  ==> real_le x' b)
         ==> (!x'.
                  x' IN
                  {sum (x INTER (0..n))
                   (\i. real_inv (real_pow (real_of_num 3) i)) | 
                  n IN
                  (:num)}
                  ==> real_le x'
                      (sup
                      {sum (x INTER (0..n))
                       (\i. real_inv (real_pow (real_of_num 3) i)) | 
                      n IN
                      (:num)})) /\
             (!b.
                  (!x'.
                       x' IN
                       {sum (x INTER (0..n))
                        (\i. real_inv (real_pow (real_of_num 3) i)) | 
                       n IN
                       (:num)}
                       ==> real_le x' b)
                  ==> real_le
                      (sup
                      {sum (x INTER (0..n))
                       (\i. real_inv (real_pow (real_of_num 3) i)) | 
                      n IN
                      (:num)})
                      b))
        ==> real_le
            (sum (x INTER (0..n))
            (\i. real_inv (real_pow (real_of_num 3) i)))
            (sup
            {sum (x INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}) [119]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC; IN_UNIV]),66,65,64,118;
        real_le
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i)))
        (sup
        {sum (x INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}) [120]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPEC
     (parse_term
        "{ sum (x INTER (0..n)) (\\i. inv(&3 pow i)) | n IN (:num) }") SUP)),66,65,64,119;
        real_lt
        (sup
        {sum (y INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i))) /\
        real_le
        (sum (x INTER (0..n))
        (\i. real_inv (real_pow (real_of_num 3) i)))
        (sup
        {sum (x INTER (0..n))
         (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}) [121]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),66,65,64,112,120;
        ?z.
            real_lt
            (sup
            {sum (y INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)})
            z /\
            real_le z
            (sup
            {sum (x INTER (0..n))
             (\i. real_inv (real_pow (real_of_num 3) i)) | n IN (:num)}) [122]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "sum (x INTER (0..n)) (\\i. inv(&3 pow i))")),66,65,64,121;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "!z:real. y < z /\\ z <= x ==> ~(x = y)"))),66,65,64,122;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),63;
    !x y.
    (?x'. x' IN x /\ ~(x' IN y) /\ (!m. m < x' ==> ~ ~((m IN x) = (m IN y))))
    ==> ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)}) [123]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),62;
    ((!x y x'.
    (!m. m < x' ==> ~ ~((m IN x) = (m IN y))) =
    (!m. m < x' ==> ~ ~((m IN y) = (m IN x)))) /\
    (!x y.
    ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                      (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                      (:num)}) =
    ~(sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                      (:num)} =
    sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                      (:num)}))) /\
    (!x y.
    (?x'.
    x' IN x /\ ~(x' IN y) /\ (!m. m < x' ==> ~ ~((m IN x) = (m IN y))))
    ==> ~(sup
     {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | 
     n IN
     (:num)} =
     sup
     {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | 
     n IN
     (:num)})) [124] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),61,123;
    !x y.
    (?x'.
    ~((x' IN x) = (x' IN y)) /\
    (!m. m < x' ==> ~ ~((m IN x) = (m IN y))))
    ==> ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                        (:num)}) [125]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [IN]
     (parse_term
        "((!P Q n. R P Q n <=> R Q P n) /\\ (!P Q. S P Q <=> S Q P)) /\\\n      (!P Q. (?n. n IN P /\\ ~(n IN Q) /\\ R P Q n) ==> S P Q)\n      ==> !P Q. (?n:num. ~(n IN P <=> n IN Q) /\\ R P Q n) ==> S P Q"))),124;
    (?x'. ~((x' IN x) = (x' IN y)) /\ (!m. m < x' ==> ~ ~((m IN x) = (m IN y))))
    ==> ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                    (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                    (:num)}) [126] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun w -> SPEC_TAC (w, w))
  [parse_term "y:num->bool"; parse_term "x:num->bool"]),125;
    (?x'. ~((x' IN x) = (x' IN y)))
    ==> ~(sup
    {sum (x INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                    (:num)} =
    sup
    {sum (y INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | n IN
                                                                    (:num)}) [127]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),126;
    ~(x = y)
    ==> ~((\s.
     sup
     {sum (s INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | 
     n IN
     (:num)})
    x =
    (\s.
     sup
     {sum (s INTER (0..n)) (\i. real_inv (real_pow (real_of_num 3) i)) | 
     n IN
     (:num)})
    y) [128]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; NOT_FORALL_THM])),127;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM])),128;
  ?(f :(num->bool)->real).
      !x y.
          (f :(num->bool)->real) x = (f :(num->bool)->real) y ==> x = y [129]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\s:num->bool. sup { sum (s INTER (0..n)) (\\i. inv(&3 pow i)) |\n                                    n IN (:num) }")),60;
  (:num->bool) <=_c (:real) [130]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; IN_UNIV]),129;
  (:real) <=_c (:num->bool) /\ (:num->bool) <=_c (:real) [131]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),59,130;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM]),131;
|miz}));;

let UNCOUNTABLE_REAL = Miz3_inline.prove
 (`~COUNTABLE(:real)`,
  ("@binding:Library/card.ml:2515:4:UNCOUNTABLE_REAL:0", {miz|~COUNTABLE (:real)
proof
  (:num->bool) =_c (:real) [sufficient4] by (ONCE_REWRITE_TAC [CARD_EQ_SYM] THEN REWRITE_TAC [CARD_EQ_REAL]);
  (:num->bool) <=_c (:real) [sufficient3] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient4;
  (:num) <_c (:num->bool) /\ (:num->bool) <=_c (:real) [sufficient2] by REWRITE_TAC [CANTOR_THM_UNIV], sufficient3;
  (:num) <_c (:real) [sufficient] by TRANS_TAC CARD_LTE_TRANS `(:num->bool)`, sufficient2;
qed by REWRITE_TAC [COUNTABLE; CARD_NOT_LE; ge_c], sufficient;
|miz}));;

let CARD_EQ_REAL_IMP_UNCOUNTABLE = Miz3_inline.prove
 (`!s. s =_c (:real) ==> ~COUNTABLE s`,
  ("@binding:Library/card.ml:2522:4:CARD_EQ_REAL_IMP_UNCOUNTABLE:0", {miz|!(s:?168826->bool). (s =_c (:real) ==> ~COUNTABLE s)
proof
  let s be ?168826->bool;
  assume s =_c (:real) [hyp];
  ((:real) =_c s ==> COUNTABLE (:real)) ==> false [sufficient] by (REWRITE_TAC [UNCOUNTABLE_REAL] THEN ASM_MESON_TAC [CARD_EQ_SYM]), hyp;
qed by DISCH_THEN
  ((o) ((o) MP_TAC (ISPEC `(:real)`))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] CARD_EQ_COUNTABLE))), hyp, sufficient;
|miz}));;

let COUNTABLE_IMP_CARD_LT_REAL = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE s ==> s <_c (:real)`,
  ("@binding:Library/card.ml:2529:4:COUNTABLE_IMP_CARD_LT_REAL:0", {miz|!(s:A->bool). (COUNTABLE s ==> s <_c (:real)) by (REWRITE_TAC [GSYM CARD_NOT_LE] THEN ASM_MESON_TAC [CARD_LE_COUNTABLE; UNCOUNTABLE_REAL]);
|miz}));;

let CARD_LT_NUM_REAL = Miz3_inline.prove
 (`(:num) <_c (:real)`,
  ("@binding:Library/card.ml:2534:4:CARD_LT_NUM_REAL:0", {miz|(:num) <_c (:real) by SIMP_TAC [COUNTABLE_IMP_CARD_LT_REAL; NUM_COUNTABLE];
|miz}));;

let CARD_EQ_REAL_SUBSET = Miz3_inline.prove
 (`!s a b:real.
        a < b /\ (!x. a < x /\ x < b ==> x IN s) ==> s =_c (:real)`,
  ("@binding:Library/card.ml:2538:4:CARD_EQ_REAL_SUBSET:0", {miz|!(s:real->bool) a b. (a < b /\ (forall x. a < x /\ x < b ==> x IN s) ==> s =_c (:real))
proof
  let s be real->bool;
  let a b be real;
  assume a < b /\ (forall x. a < x /\ x < b ==> x IN s) [hyp];
  a < b [part] by MESON_TAC, hyp;
  forall x. a < x /\ x < b ==> x IN s [part2] by MESON_TAC, hyp;
  exists f.
      (forall (x :real). f (x :real) IN s) /\
      (forall (x :real) y. f (x :real) = f y ==> (x :real) = y) [sufficient2]
  proof
    take \x. (a + b) / &2 + (b - a) / &2 * x / (&1 + abs x);
    (forall (x :real).
         (a + b) / &2 + (b - a) / &2 * (x :real) / (&1 + abs (x :real)) IN
         s) /\
    (forall (x :real) y.
         (b - a) / &2 = &0 \/ (x :real) = y ==> (x :real) = y) [sufficient4]
    proof
      thus forall x. (a + b) / &2 + (b - a) / &2 * x / (&1 + abs x) IN s
      proof
        let x be real;
        (b - a) * -- &1 < (b - a) * x / (&1 + abs x) /\
        (b - a) * x / (&1 + abs x) < (b - a) * &1 [sufficient6] by (ASM_SIMP_TAC [REAL_LT_LMUL_EQ; REAL_SUB_LT; REAL_BOUNDS_LT] THEN REWRITE_TAC [REAL_SHRINK_RANGE]), part;
        a < (a + b) / &2 + (b - a) / &2 * x / (&1 + abs x) /\
        (a + b) / &2 + (b - a) / &2 * x / (&1 + abs x) < b [sufficient5] by REWRITE_TAC
          [REAL_ARITH
             `(a < (a + b) / &2 + (b - a) / &2 * x <=>
             (b - a) * -- &1 < (b - a) * x) /\
            ((a + b) / &2 + (b - a) / &2 * x < b <=>
             (b - a) * x < (b - a) * &1)`], sufficient6;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, sufficient5;
      thus forall (x :real) y.
          (b - a) / &2 = &0 \/ (x :real) = y ==> (x :real) = y by ASM_REAL_ARITH_TAC, part;
    end;
    (forall x. (a + b) / &2 + (b - a) / &2 * x / (&1 + abs x) IN s) /\
    (forall x y.
         (b - a) / &2 = &0 \/ x / (&1 + abs x) = y / (&1 + abs y) ==> x = y) [sufficient3] by REWRITE_TAC [REAL_SHRINK_EQ], sufficient4;
  qed by REWRITE_TAC [REAL_EQ_ADD_LCANCEL; REAL_EQ_MUL_LCANCEL], sufficient3;
  (:real) <=_c s [sufficient] by REWRITE_TAC [le_c; IN_UNIV], sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_UNIV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinal exponentiation.                                                  *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("^_c",(24,"left"));;

let exp_c = new_definition
  `s ^_c t = {f:B->A | (!x. x IN t ==> f x IN s) /\
                       (!x. ~(x IN t) ==> f x = @y. F)}`;;

let EXP_C = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
        s ^_c t = {f:B->A | IMAGE f t SUBSET s /\ EXTENSIONAL t f}`,
  ("@binding:Library/card.ml:2568:4:EXP_C:0", {miz|!(s:A->bool) (t:B->bool). (s ^_c t = {f | IMAGE f t SUBSET s /\ EXTENSIONAL t f}) by REWRITE_TAC [EXTENSIONAL; ARB; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE; exp_c];
|miz}));;

let CARD_EXP_UNIV = Miz3_inline.prove
 (`(:A) ^_c (:B) = (:B->A)`,
  ("@binding:Library/card.ml:2574:4:CARD_EXP_UNIV:0", {miz|(:A) ^_c (:B) = (:B->A) by (REWRITE_TAC [exp_c; IN_UNIV] THEN SET_TAC []);
|miz}));;

let CARD_EXP_GRAPH = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        (s ^_c t) =_c {R:B->A->bool | (!x y. R x y ==> x IN t /\ y IN s) /\
                                      (!x. x IN t ==> ?!y. R x y)}`,
  ("@binding:Library/card.ml:2578:4:CARD_EXP_GRAPH:0", {miz|!(s:A->bool) (t:B->bool). (s ^_c t =_c
{R | (forall x y. R x y ==> x IN t /\ y IN s) /\
     (forall x. x IN t ==> (existsunique y. R x y))})
proof
  let s be A->bool;
  let t be B->bool;
  (forall f.
       (forall x. x IN t ==> f x IN s) /\
       (forall x. ~(x IN t) ==> f x = (@y. false))
       ==> (\f x y. x IN t /\ f x = y) f IN
           {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
                (forall x. x IN t ==> (existsunique y. R x y))} /\
           (\R x. if x IN t then @y. R x y else @y. false)
           ((\f x y. x IN t /\ f x = y) f) =
           f) /\
  (forall R.
       (forall x y. R x y ==> x IN t /\ y IN s) /\
       (forall x. x IN t ==> (existsunique y. R x y))
       ==> (\R x. if x IN t then @y. R x y else @y. false) R IN
           {f | (forall x. x IN t ==> f x IN s) /\
                (forall x. ~(x IN t) ==> f x = (@y. false))} /\
           (\f x y. x IN t /\ f x = y)
           ((\R x. if x IN t then @y. R x y else @y. false) R) =
           R) [sufficient2] by (SIMP_TAC [IN_ELIM_THM; FUN_EQ_THM] THEN MESON_TAC []);
  exists f g.
      (forall f'.
           (forall x. x IN t ==> f' x IN s) /\
           (forall x. ~(x IN t) ==> f' x = (@y. false))
           ==> f f' IN
               {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
                    (forall x. x IN t ==> (existsunique y. R x y))} /\
               g (f f') = f') /\
      (forall R.
           (forall x y. R x y ==> x IN t /\ y IN s) /\
           (forall x. x IN t ==> (existsunique y. R x y))
           ==> g R IN
               {f | (forall x. x IN t ==> f x IN s) /\
                    (forall x. ~(x IN t) ==> f x = (@y. false))} /\
               f (g R) = R) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\f:B->A x y. x IN t /\ f x = y`;
    `\(R:B->A->bool) x. if x IN t then @y. R x y else @y. F`], sufficient2;
qed by REWRITE_TAC [EQ_C_BIJECTIONS; exp_c; FORALL_IN_GSPEC], sufficient;
|miz}));;

let CARD_EXP_GRAPH_PAIRED = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        (s ^_c t) =_c {R:B#A->bool | (!x y. R(x,y) ==> x IN t /\ y IN s) /\
                                     (!x. x IN t ==> ?!y. R(x,y))}`,
  ("@binding:Library/card.ml:2588:4:CARD_EXP_GRAPH_PAIRED:0", {miz|!(s:A->bool) (t:B->bool). (s ^_c t =_c
{R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
     (forall x. x IN t ==> (existsunique y. R (x,y)))})
proof
  now [sufficient2]
    let s be A->bool;
    let t be B->bool;
    thus s ^_c t =_c
    {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
         (forall x. x IN t ==> (existsunique y. R x y))}
    ==> s ^_c t =_c
        {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
             (forall x. x IN t ==> (existsunique y. R (x,y)))}
    proof
      (forall R.
           (forall x y. R x y ==> x IN t /\ y IN s) /\
           (forall x. x IN t ==> (existsunique y. R x y))
           ==> (\R (x,y). R x y) R IN
               {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
                    (forall x. x IN t ==> (existsunique y. R (x,y)))} /\
               (\R x y. R (x,y)) ((\R (x,y). R x y) R) = R) /\
      (forall R.
           (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
           (forall x. x IN t ==> (existsunique y. R (x,y)))
           ==> (\R x y. R (x,y)) R IN
               {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
                    (forall x. x IN t ==> (existsunique y. R x y))} /\
               (\R (x,y). R x y) ((\R x y. R (x,y)) R) = R) [sufficient5] by REWRITE_TAC [IN_ELIM_THM; FORALL_PAIR_THM; FUN_EQ_THM];
      exists f g.
          (forall R.
               (forall x y. R x y ==> x IN t /\ y IN s) /\
               (forall x. x IN t ==> (existsunique y. R x y))
               ==> f R IN
                   {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
                        (forall x. x IN t ==> (existsunique y. R (x,y)))} /\
                   g (f R) = R) /\
          (forall R.
               (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
               (forall x. x IN t ==> (existsunique y. R (x,y)))
               ==> g R IN
                   {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
                        (forall x. x IN t ==> (existsunique y. R x y))} /\
                   f (g R) = R) [sufficient4] by MAP_EVERY EXISTS_TAC
        [`\(R:B->A->bool) (x,y). R x y`;
        `\(R:B#A->bool) x y. R(x,y)`], sufficient5;
      {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
           (forall x. x IN t ==> (existsunique y. R x y))} =_c
      {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
           (forall x. x IN t ==> (existsunique y. R (x,y)))} [sufficient3] by REWRITE_TAC [EQ_C_BIJECTIONS; FORALL_IN_GSPEC], sufficient4;
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS), sufficient3;
  end;
  (!(s :A->bool).
   (!(t :B->bool).
    s ^_c t =_c
    {R | (forall x y. R x y ==> x IN t /\ y IN s) /\
         (forall x. x IN t ==> (existsunique y. R x y))}))
  ==> (!(s :A->bool).
       (!(t :B->bool).
        s ^_c t =_c
        {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
             (forall x. x IN t ==> (existsunique y. R (x,y)))})) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC CARD_EXP_GRAPH, sufficient;
|miz}));;

let CARD_EXP_0 = Miz3_inline.prove
 (`!s c:C. (s:A->bool) ^_c ({}:B->bool) =_c {c}`,
  ("@binding:Library/card.ml:2601:4:CARD_EXP_0:0", {miz|!(s:A->bool) (c:C). (s ^_c ({} :B->bool) =_c {c})
proof
  let s be A->bool;
  let c be C;
  {(f :B->A) | (f :B->A) = (\x. @y. false)} =_c {c} [sufficient2] by (REWRITE_TAC [SET_RULE `{x | x = a} = {a}`] THEN SIMP_TAC [CARD_EQ_CARD; FINITE_SING; CARD_SING]);
  {(f :B->A) | forall x. (f :B->A) x = (@y. false)} =_c {c} [sufficient] by ONCE_REWRITE_TAC [GSYM FUN_EQ_THM], sufficient2;
qed by REWRITE_TAC [exp_c; NOT_IN_EMPTY], sufficient;
|miz}));;

let CARD_EXP_ZERO = Miz3_inline.prove
 (`!s:B->bool c:C. ({}:A->bool) ^_c s =_c if s = {} then {c} else {}`,
  ("@binding:Library/card.ml:2608:4:CARD_EXP_ZERO:0", {miz|(!(s :B->bool).
 (!(c :C). ({} :A->bool) ^_c s =_c (if s = {} then {c} else {}))) [1]
proof
  let s be B->bool;
  let c be C;
  s = {}
  ==> {(f :B->A) | (!x. x IN s ==> (f :B->A) x IN {}) /\
                   (!x. ~(x IN s) ==> (f :B->A) x = (@y. F))} =_c
      {c} [2]
  proof
    assume s = {} [3];
    {(\(x :B). @(y :A). F)} =_c {c} [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [CARD_EQ_CARD; FINITE_SING; CARD_SING]),3;
    {(f :B->A) | (f :B->A) = (\x. @y. F)} =_c {c} [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x = a} = {a}")]),3,4;
    {(f :B->A) | !x. (f :B->A) x = (@y. F)} =_c {c} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM FUN_EQ_THM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),3,6;
  ~(s = {})
  ==> {f | (!x. x IN s ==> f x IN {}) /\
           (!x. ~(x IN s) ==> f x = (@(y :A). F))} =_c
      ({} :C->bool) [7]
  proof
    assume ~(s = {}) [8];
    {(f :B->A) | F} =_c ({} :C->bool) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CARD_EQ_EMPTY; EMPTY_GSPEC]),8;
    {f | (!x. ~(x IN s)) /\ (!x. ~(x IN s) ==> f x = (@(y :A). F))} =_c
    ({} :C->bool) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "~(s = {}) ==> ~(!x. ~(x IN s))")]),8,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),8,10;
  {(f :B->A) | (!x. x IN s ==> (f :B->A) x IN {}) /\
               (!x. ~(x IN s) ==> (f :B->A) x = (@y. F))} =_c
  (if s = {} then {c} else {}) [11]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [exp_c]),11;
|miz}));;

let CARD_EXP_ADD = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        s ^_c (t +_c u) =_c (s ^_c t) *_c (s ^_c u)`,
  ("@binding:Library/card.ml:2618:4:CARD_EXP_ADD:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  (!(u :C->bool). s ^_c (t +_c u) =_c s ^_c t *_c s ^_c u))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool).
    (!(u :C->bool). s ^_c (t +_c u) =_c s ^_c t *_c s ^_c u))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    let u be C->bool;
    !f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
    ==> f x = (@y. F))
    ==> (!x.
       (if ?x'. x' IN t /\ INL x' = x
        then if (@x'. x' IN t /\ INL x' = x) IN t
             then f (INL (@x'. x' IN t /\ INL x' = x))
             else @x. F
        else if ?y. y IN u /\ INR y = x
             then if (@y. y IN u /\ INR y = x) IN u
                  then f (INR (@y. y IN u /\ INR y = x))
                  else @x. F
             else @y. F) =
       f x) [3]
    proof
      let f be B+C->A;
      (!x.
           ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
           ==> f x = (@y. F))
      ==> (!y. y IN u ==> f (INR y) IN s)
      ==> (!x. x IN t ==> f (INL x) IN s)
      ==> (!x.
               (if ?x'. x' IN t /\ INL x' = x
                then if (@x'. x' IN t /\ INL x' = x) IN t
                     then f (INL (@x'. x' IN t /\ INL x' = x))
                     else @x. F
                else if ?y. y IN u /\ INR y = x
                     then if (@y. y IN u /\ INR y = x) IN u
                          then f (INR (@y. y IN u /\ INR y = x))
                          else @x. F
                     else @y. F) =
               f x) [4]
      proof
        assume !x.
                   ~((?x'. x' IN t /\ x = INL x') \/
                     (?y. y IN u /\ x = INR y))
                   ==> f x = (@y. F) [5];
        assume !y. y IN u ==> f (INR y) IN s [6];
        assume !x. x IN t ==> f (INL x) IN s [7];
        !a.
            (if ?x. x IN t /\ x = a
             then if (@x. x IN t /\ x = a) IN t
                  then f (INL (@x. x IN t /\ x = a))
                  else @x. F
             else @y. F) =
            f (INL a) [8]
        proof
          let a be B;
          (?x. x IN t /\ x = a)
          ==> (if (@x. x IN t /\ x = a) IN t
               then f (INL (@x. x IN t /\ x = a))
               else @x. F) =
              f (INL a) [9]
          proof
            assume ?x. x IN t /\ x = a [10];
            f (INL a) =
            (if (@x. x IN t /\ x = a) IN t
             then f (INL (@x. x IN t /\ x = a))
             else @x. F) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [injectivity "sum"; distinctness "sum"]),7,6,5,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),7,6,5,10,11;
          ~(?x. x IN t /\ x = a) ==> (@y. F) = f (INL a) [12]
          proof
            assume ~(?x. x IN t /\ x = a) [13];
            ~((?x. x IN t /\ (INL :B->B+C) a = (INL :B->B+C) x) \/
              (?y. y IN u /\ (INL :B->B+C) a = INR y)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [injectivity "sum"; distinctness "sum"]),7,6,13;
            f (INL a) = (@y. F) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY (FIRST_X_ASSUM MATCH_MP_TAC)),7,6,5,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),7,6,5,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),7,6,5,9,12;
        !a.
            (if ?y. y IN u /\ y = a
             then if (@y. y IN u /\ y = a) IN u
                  then f (INR (@y. y IN u /\ y = a))
                  else @x. F
             else @y. F) =
            f (INR a) [16]
        proof
          let a be C;
          (?y. y IN u /\ y = a)
          ==> (if (@y. y IN u /\ y = a) IN u
               then f (INR (@y. y IN u /\ y = a))
               else @x. F) =
              f (INR a) [17]
          proof
            assume ?y. y IN u /\ y = a [18];
            f (INR a) =
            (if (@y. y IN u /\ y = a) IN u
             then f (INR (@y. y IN u /\ y = a))
             else @x. F) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [injectivity "sum"; distinctness "sum"]),7,6,5,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),7,6,5,18,19;
          ~(?y. y IN u /\ y = a) ==> (@y. F) = f (INR a) [20]
          proof
            assume ~(?y. y IN u /\ y = a) [21];
            ~((?x. x IN t /\ (INR :C->B+C) a = INL x) \/
              (?y. y IN u /\ (INR :C->B+C) a = (INR :C->B+C) y)) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [injectivity "sum"; distinctness "sum"]),7,6,21;
            f (INR a) = (@y. F) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY (FIRST_X_ASSUM MATCH_MP_TAC)),7,6,5,21,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),7,6,5,21,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),7,6,5,17,20;
        (!a.
             (if ?x. x IN t /\ x = a
              then if (@x. x IN t /\ x = a) IN t
                   then f (INL (@x. x IN t /\ x = a))
                   else @x. F
              else @y. F) =
             f (INL a)) /\
        (!a.
             (if ?y. y IN u /\ y = a
              then if (@y. y IN u /\ y = a) IN u
                   then f (INR (@y. y IN u /\ y = a))
                   else @x. F
              else @y. F) =
             f (INR a)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),7,6,5,8,16;
        (!a.
             (if ?x. x IN t /\ INL x = (INL a :B+C)
              then if (@x. x IN t /\ INL x = (INL a :B+C)) IN t
                   then f (INL (@x. x IN t /\ INL x = (INL a :B+C)))
                   else @x. F
              else if ?y. y IN u /\ INR y = (INL a :B+C)
                   then if (@y. y IN u /\ INR y = (INL a :B+C)) IN u
                        then f
                             (INR (@y. y IN u /\ INR y = (INL a :B+C)))
                        else @x. F
                   else @y. F) =
             f (INL a :B+C)) /\
        (!a.
             (if ?x. x IN t /\ INL x = (INR a :B+C)
              then if (@x. x IN t /\ INL x = (INR a :B+C)) IN t
                   then f (INL (@x. x IN t /\ INL x = (INR a :B+C)))
                   else @x. F
              else if ?y. y IN u /\ INR y = (INR a :B+C)
                   then if (@y. y IN u /\ INR y = (INR a :B+C)) IN u
                        then f
                             (INR (@y. y IN u /\ INR y = (INR a :B+C)))
                        else @x. F
                   else @y. F) =
             f (INR a :B+C)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [injectivity "sum"; distinctness "sum"; PAIR_EQ]),7,6,5,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC sum_INDUCT),7,6,5,25;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    !f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
    ==> f x = (@y. F))
    ==> ((((!x. x IN t ==> (if x IN t then f (INL x) else @x. F) IN s) /\
     (!x.
          ~(x IN t) ==> (if x IN t then f (INL x) else @x. F) = (@y. F))) /\
    (!x. x IN u ==> (if x IN u then f (INR x) else @x. F) IN s)) /\
    (!x. ~(x IN u) ==> (if x IN u then f (INR x) else @x. F) = (@y. F))) /\
    (!x.
       (if ?x'. x' IN t /\ INL x' = x
        then if (@x'. x' IN t /\ INL x' = x) IN t
             then f (INL (@x'. x' IN t /\ INL x' = x))
             else @x. F
        else if ?y. y IN u /\ INR y = x
             then if (@y. y IN u /\ INR y = x) IN u
                  then f (INR (@y. y IN u /\ INR y = x))
                  else @x. F
             else @y. F) =
       f x) [26] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),3;
    !x y.
    (((!x'. x' IN t ==> x x' IN s) /\ (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
    (!x. x IN u ==> y x IN s)) /\
    (!x. ~(x IN u) ==> y x = (@y. F))
    ==> ((((!x'.
          x' IN t
          ==> (if ?x''. x'' IN t /\ x'' = x'
               then x (@x''. x'' IN t /\ x'' = x')
               else @y. F) IN
              s) /\
     (!y'.
          y' IN u
          ==> (if ?y''. y'' IN u /\ y'' = y'
               then y (@y''. y'' IN u /\ y'' = y')
               else @y. F) IN
              s)) /\
    (!x'.
         ~((?x. x IN t /\ x' = INL x) \/ (?y. y IN u /\ x' = INR y))
         ==> (if ?x. x IN t /\ INL x = x'
              then x (@x. x IN t /\ INL x = x')
              else if ?y. y IN u /\ INR y = x'
                   then y (@y. y IN u /\ INR y = x')
                   else @y. F) =
             (@y. F))) /\
    (!x'.
        (if x' IN t
         then if ?x''. x'' IN t /\ x'' = x'
              then x (@x''. x'' IN t /\ x'' = x')
              else @y. F
         else @x. F) =
        x x')) /\
    (!x.
       (if x IN u
        then if ?y. y IN u /\ y = x
             then y (@y. y IN u /\ y = x)
             else @y. F
        else @x. F) =
       y x) [27] from MESON_TAC [];
    (!f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
    ==> f x = (@y. F))
    ==> ((((!x. x IN t ==> (if x IN t then f (INL x) else @x. F) IN s) /\
      (!x.
           ~(x IN t)
           ==> (if x IN t then f (INL x) else @x. F) = (@y. F))) /\
     (!x. x IN u ==> (if x IN u then f (INR x) else @x. F) IN s)) /\
    (!x. ~(x IN u) ==> (if x IN u then f (INR x) else @x. F) = (@y. F))) /\
    (!x.
        (if ?x'. x' IN t /\ INL x' = x
         then if (@x'. x' IN t /\ INL x' = x) IN t
              then f (INL (@x'. x' IN t /\ INL x' = x))
              else @x. F
         else if ?y. y IN u /\ INR y = x
              then if (@y. y IN u /\ INR y = x) IN u
                   then f (INR (@y. y IN u /\ INR y = x))
                   else @x. F
              else @y. F) =
        f x)) /\
    (!x y.
    (((!x'. x' IN t ==> x x' IN s) /\ (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
    (!x. x IN u ==> y x IN s)) /\
    (!x. ~(x IN u) ==> y x = (@y. F))
    ==> ((((!x'.
           x' IN t
           ==> (if ?x''. x'' IN t /\ x'' = x'
                then x (@x''. x'' IN t /\ x'' = x')
                else @y. F) IN
               s) /\
      (!y'.
           y' IN u
           ==> (if ?y''. y'' IN u /\ y'' = y'
                then y (@y''. y'' IN u /\ y'' = y')
                else @y. F) IN
               s)) /\
     (!x'.
          ~((?x. x IN t /\ x' = INL x) \/ (?y. y IN u /\ x' = INR y))
          ==> (if ?x. x IN t /\ INL x = x'
               then x (@x. x IN t /\ INL x = x')
               else if ?y. y IN u /\ INR y = x'
                    then y (@y. y IN u /\ INR y = x')
                    else @y. F) =
              (@y. F))) /\
    (!x'.
         (if x' IN t
          then if ?x''. x'' IN t /\ x'' = x'
               then x (@x''. x'' IN t /\ x'' = x')
               else @y. F
          else @x. F) =
         x x')) /\
    (!x.
        (if x IN u
         then if ?y. y IN u /\ y = x
              then y (@y. y IN u /\ y = x)
              else @y. F
         else @x. F) =
        y x)) [28] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),26,27;
    (!f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
    ==> f x = (@y. F))
    ==> ((((!x. x IN t ==> (if x IN t then f (INL x) else @x. F) IN s) /\
      (!x.
           ~(x IN t)
           ==> (if x IN t then f (INL x) else @x. F) = (@y. F))) /\
     (!x. x IN u ==> (if x IN u then f (INR x) else @x. F) IN s)) /\
    (!x. ~(x IN u) ==> (if x IN u then f (INR x) else @x. F) = (@y. F))) /\
    (\z.
        if ?x. x IN t /\ INL x = z
        then if (@x. x IN t /\ INL x = z) IN t
             then f (INL (@x. x IN t /\ INL x = z))
             else @x. F
        else if ?y. y IN u /\ INR y = z
             then if (@y. y IN u /\ INR y = z) IN u
                  then f (INR (@y. y IN u /\ INR y = z))
                  else @x. F
             else @y. F) =
    f) /\
    (!x y.
    (((!x'. x' IN t ==> x x' IN s) /\ (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
    (!x. x IN u ==> y x IN s)) /\
    (!x. ~(x IN u) ==> y x = (@y. F))
    ==> ((((!x'.
           x' IN t
           ==> (if ?x''. x'' IN t /\ x'' = x'
                then x (@x''. x'' IN t /\ x'' = x')
                else @y. F) IN
               s) /\
      (!y'.
           y' IN u
           ==> (if ?y''. y'' IN u /\ y'' = y'
                then y (@y''. y'' IN u /\ y'' = y')
                else @y. F) IN
               s)) /\
     (!x'.
          ~((?x. x IN t /\ x' = INL x) \/ (?y. y IN u /\ x' = INR y))
          ==> (if ?x. x IN t /\ INL x = x'
               then x (@x. x IN t /\ INL x = x')
               else if ?y. y IN u /\ INR y = x'
                    then y (@y. y IN u /\ INR y = x')
                    else @y. F) =
              (@y. F))) /\
    (\x'.
         if x' IN t
         then if ?x''. x'' IN t /\ x'' = x'
              then x (@x''. x'' IN t /\ x'' = x')
              else @y. F
         else @x. F) =
    x) /\
    (\x.
        if x IN u
        then if ?y. y IN u /\ y = x
             then y (@y. y IN u /\ y = x)
             else @y. F
        else @x. F) =
    y) [29] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),28;
    (!f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = INL x') \/ (?y. y IN u /\ x = INR y))
    ==> f x = (@y. F))
    ==> (?x y.
        (((!x'. x' IN t ==> x x' IN s) /\
          (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
         (!x. x IN u ==> y x IN s) /\
         (!x. ~(x IN u) ==> y x = (@y. F))) /\
        (\x. if x IN t then f (INL x) else @x. F) = x /\
        (\x. if x IN u then f (INR x) else @x. F) = y) /\
    (\z.
        if ?x. x IN t /\ INL x = z
        then if (@x. x IN t /\ INL x = z) IN t
             then f (INL (@x. x IN t /\ INL x = z))
             else @x. F
        else if ?y. y IN u /\ INR y = z
             then if (@y. y IN u /\ INR y = z) IN u
                  then f (INR (@y. y IN u /\ INR y = z))
                  else @x. F
             else @y. F) =
    f) /\
    (!x y.
    ((!x'. x' IN t ==> x x' IN s) /\ (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
    (!x. x IN u ==> y x IN s) /\
    (!x. ~(x IN u) ==> y x = (@y. F))
    ==> (((!x'.
          x' IN t
          ==> (if ?x''. x'' IN t /\ x'' = x'
               then x (@x''. x'' IN t /\ x'' = x')
               else @y. F) IN
              s) /\
     (!y'.
          y' IN u
          ==> (if ?y''. y'' IN u /\ y'' = y'
               then y (@y''. y'' IN u /\ y'' = y')
               else @y. F) IN
              s)) /\
    (!x'.
         ~((?x. x IN t /\ x' = INL x) \/ (?y. y IN u /\ x' = INR y))
         ==> (if ?x. x IN t /\ INL x = x'
              then x (@x. x IN t /\ INL x = x')
              else if ?y. y IN u /\ INR y = x'
                   then y (@y. y IN u /\ INR y = x')
                   else @y. F) =
             (@y. F))) /\
    (\x'.
        if x' IN t
        then if ?x''. x'' IN t /\ x'' = x'
             then x (@x''. x'' IN t /\ x'' = x')
             else @y. F
        else @x. F) =
    x /\
    (\x.
        if x IN u
        then if ?y. y IN u /\ y = x
             then y (@y. y IN u /\ y = x)
             else @y. F
        else @x. F) =
    y) [30]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1; CONJ_ASSOC]),29;
    (!f.
    ((!x. x IN t ==> f ((INL :B->B+C) x) IN s) /\
    (!y. y IN u ==> f ((INR :C->B+C) y) IN s)) /\
    (!x.
    ~((?x'. x' IN t /\ x = (INL :B->B+C) x') \/
      (?y. y IN u /\ x = (INR :C->B+C) y))
    ==> f x = (@y. F))
    ==> (?x y.
        (((!x'. x' IN t ==> x x' IN s) /\
          (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
         (!x. x IN u ==> y x IN s) /\
         (!x. ~(x IN u) ==> y x = (@y. F))) /\
        (\x. if x IN t then f ((INL :B->B+C) x) else @x. F),
        (\x. if x IN u then f ((INR :C->B+C) x) else @x. F) =
        x,y) /\
    (\z.
        if ?x. x IN t /\ (INL :B->B+C) x = z
        then if (@x. x IN t /\ (INL :B->B+C) x = z) IN t
             then f ((INL :B->B+C) (@x. x IN t /\ (INL :B->B+C) x = z))
             else @x. F
        else if ?y. y IN u /\ (INR :C->B+C) y = z
             then if (@y. y IN u /\ (INR :C->B+C) y = z) IN u
                  then f
                       ((INR :C->B+C)
                       (@y. y IN u /\ (INR :C->B+C) y = z))
                  else @x. F
             else @y. F) =
    f) /\
    (!x y.
    ((!x'. x' IN t ==> x x' IN s) /\ (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
    (!x. x IN u ==> y x IN s) /\
    (!x. ~(x IN u) ==> y x = (@y. F))
    ==> (((!x'.
          x' IN t
          ==> (if ?x''.
                      x'' IN t /\ (INL :B->B+C) x'' = (INL :B->B+C) x'
               then x
                    (@x''.
                         x'' IN t /\
                         (INL :B->B+C) x'' = (INL :B->B+C) x')
               else if ?y. y IN u /\ (INR :C->B+C) y = (INL :B->B+C) x'
                    then y
                         (@y.
                              y IN u /\
                              (INR :C->B+C) y = (INL :B->B+C) x')
                    else @y. F) IN
              s) /\
     (!y'.
          y' IN u
          ==> (if ?x. x IN t /\ (INL :B->B+C) x = (INR :C->B+C) y'
               then x
                    (@x. x IN t /\ (INL :B->B+C) x = (INR :C->B+C) y')
               else if ?y''.
                           y'' IN u /\
                           (INR :C->B+C) y'' = (INR :C->B+C) y'
                    then y
                         (@y''.
                              y'' IN u /\
                              (INR :C->B+C) y'' = (INR :C->B+C) y')
                    else @y. F) IN
              s)) /\
    (!x'.
         ~((?x. x IN t /\ x' = (INL :B->B+C) x) \/
           (?y. y IN u /\ x' = (INR :C->B+C) y))
         ==> (if ?x. x IN t /\ (INL :B->B+C) x = x'
              then x (@x. x IN t /\ (INL :B->B+C) x = x')
              else if ?y. y IN u /\ (INR :C->B+C) y = x'
                   then y (@y. y IN u /\ (INR :C->B+C) y = x')
                   else @y. F) =
             (@y. F))) /\
    (\x'.
        if x' IN t
        then if ?x''. x'' IN t /\ (INL :B->B+C) x'' = (INL :B->B+C) x'
             then x
                  (@x''.
                       x'' IN t /\ (INL :B->B+C) x'' = (INL :B->B+C) x')
             else if ?y. y IN u /\ (INR :C->B+C) y = (INL :B->B+C) x'
                  then y
                       (@y.
                            y IN u /\
                            (INR :C->B+C) y = (INL :B->B+C) x')
                  else @y. F
        else @x. F),
    (\x'.
        if x' IN u
        then if ?x. x IN t /\ (INL :B->B+C) x = (INR :C->B+C) x'
             then x (@x. x IN t /\ (INL :B->B+C) x = (INR :C->B+C) x')
             else if ?y. y IN u /\ (INR :C->B+C) y = (INR :C->B+C) x'
                  then y
                       (@y.
                            y IN u /\
                            (INR :C->B+C) y = (INR :C->B+C) x')
                  else @y. F
        else @x. F) =
    x,y) [31]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [injectivity "sum"; distinctness "sum"; PAIR_EQ]),30;
    (!f.
    ((!x. x IN t ==> f (INL x) IN s) /\ (!y. y IN u ==> f (INR y) IN s)) /\
    (!x. ~(x IN {INL x | x IN t} UNION {INR y | y IN u}) ==> f x = (@y. F))
    ==> (\f.
        (\x. if x IN t then f (INL x) else @x. F),
        (\x. if x IN u then f (INR x) else @x. F))
    f IN
    {x,y | x IN
          {f | (!x. x IN t ==> f x IN s) /\
               (!x. ~(x IN t) ==> f x = (@y. F))} /\
          y IN
          {f | (!x. x IN u ==> f x IN s) /\
               (!x. ~(x IN u) ==> f x = (@y. F))}} /\
    (\(g,h) z.
        if ?x. x IN t /\ INL x = z
        then g (@x. x IN t /\ INL x = z)
        else if ?y. y IN u /\ INR y = z
             then h (@y. y IN u /\ INR y = z)
             else @y. F)
    ((\f.
         (\x. if x IN t then f (INL x) else @x. F),
         (\x. if x IN u then f (INR x) else @x. F))
    f) =
    f) /\
    (!x y.
    x IN
    {f | (!x. x IN t ==> f x IN s) /\ (!x. ~(x IN t) ==> f x = (@y. F))} /\
    y IN
    {f | (!x. x IN u ==> f x IN s) /\ (!x. ~(x IN u) ==> f x = (@y. F))}
    ==> (\(g,h) z.
        if ?x. x IN t /\ INL x = z
        then g (@x. x IN t /\ INL x = z)
        else if ?y. y IN u /\ INR y = z
             then h (@y. y IN u /\ INR y = z)
             else @y. F)
    (x,y) IN
    {f | ((!x. x IN t ==> f (INL x) IN s) /\
         (!y. y IN u ==> f (INR y) IN s)) /\
        (!x.
             ~(x IN {INL x | x IN t} UNION {INR y | y IN u})
             ==> f x = (@y. F))} /\
    (\f.
        (\x. if x IN t then f (INL x) else @x. F),
        (\x. if x IN u then f (INR x) else @x. F))
    ((\(g,h) z.
         if ?x. x IN t /\ INL x = z
         then g (@x. x IN t /\ INL x = z)
         else if ?y. y IN u /\ INR y = z
              then h (@y. y IN u /\ INR y = z)
              else @y. F)
    (x,y)) =
    x,y) [32]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; IN_UNION])),31;
    ?f g.
    (!f'.
    ((!x. x IN t ==> f' (INL x) IN s) /\
    (!y. y IN u ==> f' (INR y) IN s)) /\
    (!x.
        ~(x IN {INL x | x IN t} UNION {INR y | y IN u})
        ==> f' x = (@y. F))
    ==> f f' IN
       {x,y | x IN
              {f | (!x. x IN t ==> f x IN s) /\
                   (!x. ~(x IN t) ==> f x = (@y. F))} /\
              y IN
              {f | (!x. x IN u ==> f x IN s) /\
                   (!x. ~(x IN u) ==> f x = (@y. F))}} /\
       g (f f') = f') /\
    (!x y.
    x IN
    {f | (!x. x IN t ==> f x IN s) /\ (!x. ~(x IN t) ==> f x = (@y. F))} /\
    y IN
    {f | (!x. x IN u ==> f x IN s) /\ (!x. ~(x IN u) ==> f x = (@y. F))}
    ==> g (x,y) IN
       {f | ((!x. x IN t ==> f (INL x) IN s) /\
             (!y. y IN u ==> f (INR y) IN s)) /\
            (!x.
                 ~(x IN {INL x | x IN t} UNION {INR y | y IN u})
                 ==> f x = (@y. F))} /\
       f (g (x,y)) = x,y) [33]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "\\f:B+C->A. (\\x. if x IN t then f(INL x) else @x. F),\n                (\\x. if x IN u then f(INR x) else @x. F)";
  parse_term
    "\\(g:B->A,h:C->A) z. if ?x. x IN t /\\ INL x = z\n                         then g(@x. x IN t /\\ INL x = z)\n                         else if ?y. y IN u /\\ INR y = z\n                         then h(@y. y IN u /\\ INR y = z)\n                         else @y. F"]),32;
    ?f g.
    (!x.
    x IN
    {f | (!x. x IN {INL x | x IN t} UNION {INR y | y IN u} ==> f x IN s) /\
        (!x.
             ~(x IN {INL x | x IN t} UNION {INR y | y IN u})
             ==> f x = (@y. F))}
    ==> f x IN
       {x,y | x IN
              {f | (!x. x IN t ==> f x IN s) /\
                   (!x. ~(x IN t) ==> f x = (@y. F))} /\
              y IN
              {f | (!x. x IN u ==> f x IN s) /\
                   (!x. ~(x IN u) ==> f x = (@y. F))}} /\
       g (f x) = x) /\
    (!y.
    y IN
    {x,y | x IN
          {f | (!x. x IN t ==> f x IN s) /\
               (!x. ~(x IN t) ==> f x = (@y. F))} /\
          y IN
          {f | (!x. x IN u ==> f x IN s) /\
               (!x. ~(x IN u) ==> f x = (@y. F))}}
    ==> g y IN
       {f | (!x.
                 x IN {INL x | x IN t} UNION {INR y | y IN u}
                 ==> f x IN s) /\
            (!x.
                 ~(x IN {INL x | x IN t} UNION {INR y | y IN u})
                 ==> f x = (@y. F))} /\
       f (g y) = y) [34]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_UNION; FORALL_IN_GSPEC]),33;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [add_c; mul_c; exp_c; EQ_C_BIJECTIONS]),34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_EXP_MUL = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        s ^_c (t *_c u) =_c (s ^_c t) ^_c u`,
  ("@binding:Library/card.ml:2642:4:CARD_EXP_MUL:0", {miz|(!(s :A->bool).
 (!(t :B->bool). (!(u :C->bool). s ^_c (t *_c u) =_c s ^_c t ^_c u))) [1]
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  !f x x'.
      x' IN t
      ==> x IN u
      ==> (!p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F))
      ==> (!x y. x IN t /\ y IN u ==> f (x,y) IN s)
      ==> (if x IN u then \x'. f (x',x) else @x. F) x' IN s [2]
  proof
    let f be B#C->A;
    let x be C;
    let x' be B;
    assume x' IN t [3];
    assume x IN u [4];
    assume !p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F) [5];
    assume !x y. x IN t /\ y IN u ==> f (x,y) IN s [6];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,3;
  !f x x'.
      ~(x' IN t)
      ==> x IN u
      ==> (!p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F))
      ==> (!x y. x IN t /\ y IN u ==> f (x,y) IN s)
      ==> (if x IN u then \x'. f (x',x) else @x. F) x' = (@y. F) [7]
  proof
    let f be B#C->A;
    let x be C;
    let x' be B;
    assume ~(x' IN t) [8];
    assume x IN u [9];
    assume !p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F) [10];
    assume !x y. x IN t /\ y IN u ==> f (x,y) IN s [11];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),11,10,9,8;
  !f x x'.
      ~(x IN u)
      ==> (!p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F))
      ==> (!x y. x IN t /\ y IN u ==> f (x,y) IN s)
      ==> (if x IN u then \x'. f (x',x) else @x. F) x' = (@y. F) x' [12]
  proof
    let f be B#C->A;
    let x be C;
    let x' be B;
    assume ~(x IN u) [13];
    assume !p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F) [14];
    assume !x y. x IN t /\ y IN u ==> f (x,y) IN s [15];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),15,14,13;
  !f p1 p2.
      (!p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F))
      ==> (!x y. x IN t /\ y IN u ==> f (x,y) IN s)
      ==> (if p1 IN t /\ p2 IN u
           then (if p2 IN u then \x. f (x,p2) else @x. F) p1
           else @x. F) =
          f (p1,p2) [16]
  proof
    let f be B#C->A;
    let p1 be B;
    let p2 be C;
    assume !p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F) [17];
    assume !x y. x IN t /\ y IN u ==> f (x,y) IN s [18];
    (if p1 IN t /\ p2 IN u then f (p1,p2) else @x. F) = f (p1,p2) [19]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),18,17;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),18,17,19;
  !f y x.
      y IN u
      ==> x IN t
      ==> (!x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x'))
      ==> (!x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)))
      ==> (if x IN t /\ y IN u then f y x else @x. F) IN s [20]
  proof
    let f be C->B->A;
    let y be C;
    let x be B;
    assume y IN u [21];
    assume x IN t [22];
    assume !x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x') [23];
    assume !x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)) [24];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),24,23,22,21;
  !f p2 p1.
      ~(p1 IN t)
      ==> (!x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x'))
      ==> (!x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)))
      ==> (if p1 IN t /\ p2 IN u then f p2 p1 else @x. F) = (@y. F) [25]
  proof
    let f be C->B->A;
    let p2 be C;
    let p1 be B;
    assume ~(p1 IN t) [26];
    assume !x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x') [27];
    assume !x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)) [28];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),28,27,26;
  !f p2 p1.
      ~(p2 IN u)
      ==> (!x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x'))
      ==> (!x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)))
      ==> (if p1 IN t /\ p2 IN u then f p2 p1 else @x. F) = (@y. F) [29]
  proof
    let f be C->B->A;
    let p2 be C;
    let p1 be B;
    assume ~(p2 IN u) [30];
    assume !x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x') [31];
    assume !x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)) [32];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),32,31,30;
  !f x x'.
      (!x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x'))
      ==> (!x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)))
      ==> (if x IN u
           then \x'. if x' IN t /\ x IN u then f x x' else @x. F
           else @x. F)
          x' =
          f x x' [33]
  proof
    let f be C->B->A;
    let x be C;
    let x' be B;
    assume !x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x') [34];
    assume !x.
               x IN u
               ==> (!x'. x' IN t ==> f x x' IN s) /\
                   (!x'. ~(x' IN t) ==> f x x' = (@y. F)) [35];
    (if x IN u then \x'. if x' IN t then f x x' else @x. F else @x. F) x' =
    f x x' [36] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),35,34;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),35,34,36;
  (!f.
       (!x y. x IN t /\ y IN u ==> f (x,y) IN s) /\
       (!p1 p2. ~(p1 IN t) \/ ~(p2 IN u) ==> f (p1,p2) = (@y. F))
       ==> ((!x.
                 x IN u
                 ==> (!x'.
                          x' IN t
                          ==> (if x IN u then \x'. f (x',x) else @x. F)
                              x' IN
                              s) /\
                     (!x'.
                          ~(x' IN t)
                          ==> (if x IN u then \x'. f (x',x) else @x. F)
                              x' =
                              (@y. F))) /\
            (!x.
                 ~(x IN u)
                 ==> (!x'.
                          (if x IN u then \x'. f (x',x) else @x. F) x' =
                          (@y. F) x'))) /\
           (!p1 p2.
                (if p1 IN t /\ p2 IN u
                 then (if p2 IN u then \x. f (x,p2) else @x. F) p1
                 else @x. F) =
                f (p1,p2))) /\
  (!f.
       (!x.
            x IN u
            ==> (!x'. x' IN t ==> f x x' IN s) /\
                (!x'. ~(x' IN t) ==> f x x' = (@y. F))) /\
       (!x. ~(x IN u) ==> (!x'. f x x' = (@y. F) x'))
       ==> ((!x y.
                 x IN t /\ y IN u
                 ==> (if x IN t /\ y IN u then f y x else @x. F) IN s) /\
            (!p1 p2.
                 ~(p1 IN t) \/ ~(p2 IN u)
                 ==> (if p1 IN t /\ p2 IN u then f p2 p1 else @x. F) =
                     (@y. F))) /\
           (!x x'.
                (if x IN u
                 then \x'. if x' IN t /\ x IN u then f x x' else @x. F
                 else @x. F)
                x' =
                f x x')) [37]
    by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),2,7,12,16,20,25,29,33;
  (!f.
       (!x y. x IN t /\ y IN u ==> f (x,y) IN s) /\
       (!p1 p2. ~(p1 IN t /\ p2 IN u) ==> f (p1,p2) = (@y. F))
       ==> (\y. if y IN u then \x. f (x,y) else @x. F) IN
           {f | (!x.
                     x IN u
                     ==> f x IN
                         {f | (!x. x IN t ==> f x IN s) /\
                              (!x. ~(x IN t) ==> f x = (@y. F))}) /\
                (!x. ~(x IN u) ==> f x = (@y. F))} /\
           (\(x,y).
                if x IN t /\ y IN u
                then (if y IN u then \x. f (x,y) else @x. F) x
                else @x. F) =
           f) /\
  (!f.
       (!x.
            x IN u
            ==> f x IN
                {f | (!x. x IN t ==> f x IN s) /\
                     (!x. ~(x IN t) ==> f x = (@y. F))}) /\
       (!x. ~(x IN u) ==> f x = (@y. F))
       ==> (\(x,y). if x IN t /\ y IN u then f y x else @x. F) IN
           {f | (!x y. x IN t /\ y IN u ==> f (x,y) IN s) /\
                (!p1 p2. ~(p1 IN t /\ p2 IN u) ==> f (p1,p2) = (@y. F))} /\
           (\y.
                if y IN u
                then \x. if x IN t /\ y IN u then f y x else @x. F
                else @x. F) =
           f) [38]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; IN_ELIM_THM; FORALL_PAIR_THM; DE_MORGAN_THM]),37;
  (!x.
       x IN
       {f | (!x. x IN {x,y | x IN t /\ y IN u} ==> f x IN s) /\
            (!x. ~(x IN {x,y | x IN t /\ y IN u}) ==> f x = (@y. F))}
       ==> (\f y. if y IN u then \x. f (x,y) else @x. F) x IN
           {f | (!x.
                     x IN u
                     ==> f x IN
                         {f | (!x. x IN t ==> f x IN s) /\
                              (!x. ~(x IN t) ==> f x = (@y. F))}) /\
                (!x. ~(x IN u) ==> f x = (@y. F))} /\
           (\f (x,y). if x IN t /\ y IN u then f y x else @x. F)
           ((\f y. if y IN u then \x. f (x,y) else @x. F) x) =
           x) /\
  (!y.
       y IN
       {f | (!x.
                 x IN u
                 ==> f x IN
                     {f | (!x. x IN t ==> f x IN s) /\
                          (!x. ~(x IN t) ==> f x = (@y. F))}) /\
            (!x. ~(x IN u) ==> f x = (@y. F))}
       ==> (\f (x,y). if x IN t /\ y IN u then f y x else @x. F) y IN
           {f | (!x. x IN {x,y | x IN t /\ y IN u} ==> f x IN s) /\
                (!x.
                     ~(x IN {x,y | x IN t /\ y IN u}) ==> f x = (@y. F))} /\
           (\f y. if y IN u then \x. f (x,y) else @x. F)
           ((\f (x,y). if x IN t /\ y IN u then f y x else @x. F) y) =
           y) [39]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_GSPEC; FORALL_PAIR_THM; IN_ELIM_PAIR_THM])),38;
  ?f g.
      (!x.
           x IN
           {f | (!x. x IN {x,y | x IN t /\ y IN u} ==> f x IN s) /\
                (!x.
                     ~(x IN {x,y | x IN t /\ y IN u}) ==> f x = (@y. F))}
           ==> f x IN
               {f | (!x.
                         x IN u
                         ==> f x IN
                             {f | (!x. x IN t ==> f x IN s) /\
                                  (!x. ~(x IN t) ==> f x = (@y. F))}) /\
                    (!x. ~(x IN u) ==> f x = (@y. F))} /\
               g (f x) = x) /\
      (!y.
           y IN
           {f | (!x.
                     x IN u
                     ==> f x IN
                         {f | (!x. x IN t ==> f x IN s) /\
                              (!x. ~(x IN t) ==> f x = (@y. F))}) /\
                (!x. ~(x IN u) ==> f x = (@y. F))}
           ==> g y IN
               {f | (!x. x IN {x,y | x IN t /\ y IN u} ==> f x IN s) /\
                    (!x.
                         ~(x IN {x,y | x IN t /\ y IN u})
                         ==> f x = (@y. F))} /\
               f (g y) = y) [40]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\f:B#C->A y. if y IN u then \\x. f(x,y) else @x. F";
  parse_term "\\f:C->B->A (x,y). if x IN t /\\ y IN u then f y x else @x. F"]),39;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mul_c; exp_c; EQ_C_BIJECTIONS]),40;
|miz}));;

let CARD_MUL_EXP = Miz3_inline.prove
 (`!s:A->bool t:B->bool u:C->bool.
        (s *_c t) ^_c u =_c (s ^_c u) *_c (t ^_c u)`,
  ("@binding:Library/card.ml:2653:4:CARD_MUL_EXP:0", {miz|!(s:A->bool) (t:B->bool) (u:C->bool). ((s *_c t) ^_c u =_c s ^_c u *_c t ^_c u)
proof
  let s be A->bool;
  let t be B->bool;
  let u be C->bool;
  (forall f.
       (forall x.
            x IN u ==> (exists x' y. (x' IN s /\ y IN t) /\ f x = x',y)) /\
       (forall x. ~(x IN u) ==> f x = (@y. false))
       ==> ((((forall x.
                   x IN u
                   ==> (if x IN u then FST (f x) else @x. false) IN s) /\
              (forall x.
                   ~(x IN u)
                   ==> (if x IN u then FST (f x) else @x. false) =
                       (@y. false))) /\
             (forall x.
                  x IN u
                  ==> (if x IN u then SND (f x) else @x. false) IN t)) /\
            (forall x.
                 ~(x IN u)
                 ==> (if x IN u then SND (f x) else @x. false) =
                     (@y. false))) /\
           (forall x.
                (if x IN u
                 then (if x IN u then FST (f x) else @x. false),
                      (if x IN u then SND (f x) else @x. false)
                 else @x. false) =
                f x)) /\
  (forall x y.
       (((forall x'. x' IN u ==> x x' IN s) /\
         (forall x'. ~(x' IN u) ==> x x' = (@y. false))) /\
        (forall x. x IN u ==> y x IN t)) /\
       (forall x. ~(x IN u) ==> y x = (@y. false))
       ==> (((forall x'.
                  x' IN u
                  ==> (exists x'' y'.
                           (x'' IN s /\ y' IN t) /\
                           (if x' IN u then x x',y x' else @x. false) =
                           x'',y')) /\
             (forall x'.
                  ~(x' IN u)
                  ==> (if x' IN u then x x',y x' else @x. false) =
                      (@y. false))) /\
            (\x'.
                 if x' IN u
                 then FST (if x' IN u then x x',y x' else @x. false)
                 else @x. false) =
            x) /\
           (\x'.
                if x' IN u
                then SND (if x' IN u then x x',y x' else @x. false)
                else @x. false) =
           y) [sufficient5] by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [PAIR; PAIR_EQ]);
  (forall f.
       (forall x.
            x IN u ==> (exists x' y. (x' IN s /\ y IN t) /\ f x = x',y)) /\
       (forall x. ~(x IN u) ==> f x = (@y. false))
       ==> (exists x y.
                (((forall x'. x' IN u ==> x x' IN s) /\
                  (forall x'. ~(x' IN u) ==> x x' = (@y. false))) /\
                 (forall x. x IN u ==> y x IN t) /\
                 (forall x. ~(x IN u) ==> y x = (@y. false))) /\
                (\x. if x IN u then FST (f x) else @x. false) = x /\
                (\x. if x IN u then SND (f x) else @x. false) = y) /\
           (forall x.
                (if x IN u
                 then (if x IN u then FST (f x) else @x. false),
                      (if x IN u then SND (f x) else @x. false)
                 else @x. false) =
                f x)) /\
  (forall x y.
       ((forall x'. x' IN u ==> x x' IN s) /\
        (forall x'. ~(x' IN u) ==> x x' = (@y. false))) /\
       (forall x. x IN u ==> y x IN t) /\
       (forall x. ~(x IN u) ==> y x = (@y. false))
       ==> ((forall x'.
                 x' IN u
                 ==> (exists x'' y'.
                          (x'' IN s /\ y' IN t) /\
                          (if x' IN u then x x',y x' else @x. false) =
                          x'',y')) /\
            (forall x'.
                 ~(x' IN u)
                 ==> (if x' IN u then x x',y x' else @x. false) =
                     (@y. false))) /\
           (\x'.
                if x' IN u
                then FST (if x' IN u then x x',y x' else @x. false)
                else @x. false) =
           x /\
           (\x'.
                if x' IN u
                then SND (if x' IN u then x x',y x' else @x. false)
                else @x. false) =
           y) [sufficient4] by REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1; CONJ_ASSOC], sufficient5;
  (forall f.
       (forall x. x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
       (forall x. ~(x IN u) ==> f x = (@y. false))
       ==> (\x. if x IN u then FST (f x) else @x. false),
           (\x. if x IN u then SND (f x) else @x. false) IN
           {x,y | x IN
                  {f | (forall x. x IN u ==> f x IN s) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))} /\
                  y IN
                  {f | (forall x. x IN u ==> f x IN t) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))}} /\
           (forall x.
                (if x IN u
                 then (if x IN u then FST (f x) else @x. false),
                      (if x IN u then SND (f x) else @x. false)
                 else @x. false) =
                f x)) /\
  (forall x y.
       x IN
       {f | (forall x. x IN u ==> f x IN s) /\
            (forall x. ~(x IN u) ==> f x = (@y. false))} /\
       y IN
       {f | (forall x. x IN u ==> f x IN t) /\
            (forall x. ~(x IN u) ==> f x = (@y. false))}
       ==> (\x'. if x' IN u then x x',y x' else @x. false) IN
           {f | (forall x. x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
                (forall x. ~(x IN u) ==> f x = (@y. false))} /\
           (\x'.
                if x' IN u
                then FST (if x' IN u then x x',y x' else @x. false)
                else @x. false),
           (\x'.
                if x' IN u
                then SND (if x' IN u then x x',y x' else @x. false)
                else @x. false) =
           x,y) [sufficient3] by REWRITE_TAC [IN_ELIM_THM; FORALL_PAIR_THM; PAIR_EQ], sufficient4;
  (forall x.
       x IN
       {f | (forall x. x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
            (forall x. ~(x IN u) ==> f x = (@y. false))}
       ==> (\f.
                (\x. if x IN u then FST (f x) else @x. false),
                (\x. if x IN u then SND (f x) else @x. false))
           x IN
           {x,y | x IN
                  {f | (forall x. x IN u ==> f x IN s) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))} /\
                  y IN
                  {f | (forall x. x IN u ==> f x IN t) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))}} /\
           (\(g,h) x. if x IN u then g x,h x else @x. false)
           ((\f.
                 (\x. if x IN u then FST (f x) else @x. false),
                 (\x. if x IN u then SND (f x) else @x. false))
           x) =
           x) /\
  (forall y.
       y IN
       {x,y | x IN
              {f | (forall x. x IN u ==> f x IN s) /\
                   (forall x. ~(x IN u) ==> f x = (@y. false))} /\
              y IN
              {f | (forall x. x IN u ==> f x IN t) /\
                   (forall x. ~(x IN u) ==> f x = (@y. false))}}
       ==> (\(g,h) x. if x IN u then g x,h x else @x. false) y IN
           {f | (forall x. x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
                (forall x. ~(x IN u) ==> f x = (@y. false))} /\
           (\f.
                (\x. if x IN u then FST (f x) else @x. false),
                (\x. if x IN u then SND (f x) else @x. false))
           ((\(g,h) x. if x IN u then g x,h x else @x. false) y) =
           y) [sufficient2] by REWRITE_TAC [FUN_EQ_THM; FORALL_IN_GSPEC], sufficient3;
  exists f g.
      (forall x.
           x IN
           {f | (forall x. x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
                (forall x. ~(x IN u) ==> f x = (@y. false))}
           ==> f x IN
               {x,y | x IN
                      {f | (forall x. x IN u ==> f x IN s) /\
                           (forall x. ~(x IN u) ==> f x = (@y. false))} /\
                      y IN
                      {f | (forall x. x IN u ==> f x IN t) /\
                           (forall x. ~(x IN u) ==> f x = (@y. false))}} /\
               g (f x) = x) /\
      (forall y.
           y IN
           {x,y | x IN
                  {f | (forall x. x IN u ==> f x IN s) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))} /\
                  y IN
                  {f | (forall x. x IN u ==> f x IN t) /\
                       (forall x. ~(x IN u) ==> f x = (@y. false))}}
           ==> g y IN
               {f | (forall x.
                         x IN u ==> f x IN {x,y | x IN s /\ y IN t}) /\
                    (forall x. ~(x IN u) ==> f x = (@y. false))} /\
               f (g y) = y) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\f:C->A#B. (\x. if x IN u then FST(f x) else @x. F),
                  (\x. if x IN u then SND(f x) else @x. F)`;
    `\(g:C->A,h:C->B) x. if x IN u then (g x,h x) else @x. F`], sufficient2;
qed by REWRITE_TAC [mul_c; exp_c; EQ_C_BIJECTIONS], sufficient;
|miz}));;

let CARD_EXP_SING = Miz3_inline.prove
 (`!s:A->bool b:B. (s ^_c {b}) =_c s`,
  ("@binding:Library/card.ml:2666:4:CARD_EXP_SING:0", {miz|!(s:A->bool) (b:B). (s ^_c {b} =_c s)
proof
  let s be A->bool;
  let b be B;
  (forall x.
       x b IN s /\ (forall x'. ~(x' = b) ==> x x' = (@y. false))
       ==> (\f. f b) x IN s /\
           (\x y. if y = b then x else @y. false) ((\f. f b) x) = x) /\
  (forall y.
       y IN s
       ==> ((\x y. if y = b then x else @y. false) y b IN s /\
            (forall x.
                 ~(x = b)
                 ==> (\x y. if y = b then x else @y. false) y x =
                     (@y. false))) /\
           (\f. f b) ((\x y. if y = b then x else @y. false) y) = y) [sufficient4] by (SIMP_TAC [FUN_EQ_THM] THEN MESON_TAC []);
  exists f g.
      (forall x.
           x b IN s /\ (forall x'. ~(x' = b) ==> x x' = (@y. false))
           ==> f x IN s /\ g (f x) = x) /\
      (forall y.
           y IN s
           ==> (g y b IN s /\
                (forall x. ~(x = b) ==> g y x = (@y. false))) /\
               f (g y) = y) [sufficient3] by MAP_EVERY EXISTS_TAC
    [`\f:(B->A). f b`;
    `\x:A y:B. if y = b then x else @y. F`], sufficient4;
  exists f g.
      (forall x.
           x IN
           {f | f b IN s /\ (forall x. ~(x IN {b}) ==> f x = (@y. false))}
           ==> f x IN s /\ g (f x) = x) /\
      (forall y.
           y IN s
           ==> g y IN
               {f | f b IN s /\
                    (forall x. ~(x IN {b}) ==> f x = (@y. false))} /\
               f (g y) = y) [sufficient2] by REWRITE_TAC [IN_ELIM_THM; IN_SING], sufficient3;
  exists f g.
      (forall x.
           x IN
           {f | (forall x. x IN {b} ==> f x IN s) /\
                (forall x. ~(x IN {b}) ==> f x = (@y. false))}
           ==> f x IN s /\ g (f x) = x) /\
      (forall y.
           y IN s
           ==> g y IN
               {f | (forall x. x IN {b} ==> f x IN s) /\
                    (forall x. ~(x IN {b}) ==> f x = (@y. false))} /\
               f (g y) = y) [sufficient] by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [exp_c; EQ_C_BIJECTIONS], sufficient;
|miz}));;

let CARD_LE_EXP_LEFT = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool. s <=_c s' ==> s ^_c t <=_c s' ^_c t`,
  ("@binding:Library/card.ml:2675:4:CARD_LE_EXP_LEFT:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool). (s <=_c s' ==> s ^_c t <=_c s' ^_c t)
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  (exists f.
       (forall x. x IN s ==> f x IN s') /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
  ==> (exists f.
           (forall x.
                x IN
                {f | (forall x. x IN t ==> f x IN s) /\
                     (forall x. ~(x IN t) ==> f x = (@y. false))}
                ==> f x IN
                    {f | (forall x. x IN t ==> f x IN s') /\
                         (forall x. ~(x IN t) ==> f x = (@y. false))}) /\
           (forall x y.
                x IN
                {f | (forall x. x IN t ==> f x IN s) /\
                     (forall x. ~(x IN t) ==> f x = (@y. false))} /\
                y IN
                {f | (forall x. x IN t ==> f x IN s) /\
                     (forall x. ~(x IN t) ==> f x = (@y. false))} /\
                f x = f y
                ==> x = y)) [sufficient]
  proof
    assume exists f.
        (forall x. x IN s ==> f x IN s') /\
        (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [given];
    consider f such that (forall x. x IN s ==> f x IN s') /\
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [given_fact] by MESON_TAC, given;
    take \g z. if z IN t then f (g z) else @x. false;
  qed by (SIMP_TAC [IN_ELIM_THM; FUN_EQ_THM] THEN ASM_MESON_TAC []), given_fact;
qed by REWRITE_TAC [le_c; exp_c], sufficient;
|miz}));;

let CARD_LE_EXP_RIGHT = Miz3_inline.prove
 (`!s:A->bool t:B->bool t':C->bool.
      ~(s = {}) /\ t <=_c t' ==> s ^_c t <=_c s ^_c t'`,
  ("@binding:Library/card.ml:2682:4:CARD_LE_EXP_RIGHT:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  (!(t' :C->bool). ~(s = {}) /\ t <=_c t' ==> s ^_c t <=_c s ^_c t'))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool).
    (!(t' :C->bool). ~(s = {}) /\ t <=_c t' ==> s ^_c t <=_c s ^_c t'))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    let t' be C->bool;
    !f a.
    (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)
    ==> (!x. x IN t ==> f x IN t')
    ==> a IN s
    ==> (?f.
       (!x.
            x IN
            {f | (!x. x IN t ==> f x IN s) /\
                 (!x. ~(x IN t) ==> f x = (@y. F))}
            ==> f x IN
                {f | (!x. x IN t' ==> f x IN s) /\
                     (!x. ~(x IN t') ==> f x = (@y. F))}) /\
       (!x y.
            x IN
            {f | (!x. x IN t ==> f x IN s) /\
                 (!x. ~(x IN t) ==> f x = (@y. F))} /\
            y IN
            {f | (!x. x IN t ==> f x IN s) /\
                 (!x. ~(x IN t) ==> f x = (@y. F))} /\
            f x = f y
            ==> x = y)) [3]
    proof
      let f be B->C;
      let a be A;
      assume !x y. x IN t /\ y IN t /\ f x = f y ==> x = y [4];
      assume !x. x IN t ==> f x IN t' [5];
      assume a IN s [6];
      !h.
          (!x. x IN t ==> h (f x) = x)
          ==> (?f.
                   (!x.
                        x IN
                        {f | (!x. x IN t ==> f x IN s) /\
                             (!x. ~(x IN t) ==> f x = (@y. F))}
                        ==> f x IN
                            {f | (!x. x IN t' ==> f x IN s) /\
                                 (!x. ~(x IN t') ==> f x = (@y. F))}) /\
                   (!x y.
                        x IN
                        {f | (!x. x IN t ==> f x IN s) /\
                             (!x. ~(x IN t) ==> f x = (@y. F))} /\
                        y IN
                        {f | (!x. x IN t ==> f x IN s) /\
                             (!x. ~(x IN t) ==> f x = (@y. F))} /\
                        f x = f y
                        ==> x = y)) [7]
      proof
        let h be C->B;
        assume !x. x IN t ==> h (f x) = x [8];
        !x.
            (!x'. x' IN t ==> x x' IN s) /\
            (!x'. ~(x' IN t) ==> x x' = (@y. F))
            ==> (!x'.
                     x' IN t'
                     ==> (if h x' IN t then x (h x') else a) IN s) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8;
        !k l.
            ((!x. x IN t ==> k x IN s) /\
             (!x. ~(x IN t) ==> k x = (@y. F))) /\
            ((!x. x IN t ==> l x IN s) /\
             (!x. ~(x IN t) ==> l x = (@y. F))) /\
            (\c.
                 if c IN t'
                 then if h c IN t then k (h c) else a
                 else @x. F) =
            (\c.
                 if c IN t'
                 then if h c IN t then l (h c) else a
                 else @x. F)
            ==> k = l [10]
        proof
          let k l be B->A;
          (!x.
               (if x IN t'
                then if h x IN t then k (h x) else a
                else @x. F) =
               (if x IN t'
                then if h x IN t then l (h x) else a
                else @x. F))
          ==> (!x. ~(x IN t) ==> l x = (@y. F))
          ==> (!x. x IN t ==> l x IN s)
          ==> (!x. ~(x IN t) ==> k x = (@y. F))
          ==> (!x. x IN t ==> k x IN s)
          ==> (!x. k x = l x) [11]
          proof
            assume !x.
                       (if x IN t'
                        then if h x IN t then k (h x) else a
                        else @x. F) =
                       (if x IN t'
                        then if h x IN t then l (h x) else a
                        else @x. F) [12];
            assume !x. ~(x IN t) ==> l x = (@y. F) [13];
            assume !x. x IN t ==> l x IN s [14];
            assume !x. ~(x IN t) ==> k x = (@y. F) [15];
            assume !x. x IN t ==> k x IN s [16];
            !b. k b = l b [17]
            proof
              let b be B;
              b IN t ==> k b = l b [18]
              proof
                assume b IN t [19];
                (if f b IN t'
                 then if h (f b) IN t then k (h (f b)) else a
                 else @x. F) =
                (if f b IN t'
                 then if h (f b) IN t then l (h (f b)) else a
                 else @x. F)
                ==> k b = l b [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,16,15,14,13,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(f:B->C) b")))),6,5,4,8,16,15,14,13,12,19,20;
              ~(b IN t) ==> k b = l b [21]
              proof
                assume ~(b IN t) [22];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,8,16,15,14,13,12,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(b:B) IN t")),6,5,4,8,16,15,14,13,12,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:B")),6,5,4,8,16,15,14,13,12,17;
          ((!x. x IN t ==> k x IN s) /\
           (!x. ~(x IN t) ==> k x = (@y. F))) /\
          ((!x. x IN t ==> l x IN s) /\
           (!x. ~(x IN t) ==> l x = (@y. F))) /\
          (!x.
               (if x IN t'
                then if h x IN t then k (h x) else a
                else @x. F) =
               (if x IN t'
                then if h x IN t then l (h x) else a
                else @x. F))
          ==> (!x. k x = l x) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,8,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,5,4,8,23;
        !x y.
            ((!x'. x' IN t ==> x x' IN s) /\
             (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
            ((!x. x IN t ==> y x IN s) /\
             (!x. ~(x IN t) ==> y x = (@y. F))) /\
            (\c.
                 if c IN t'
                 then if h c IN t then x (h c) else a
                 else @x. F) =
            (\c.
                 if c IN t'
                 then if h c IN t then y (h c) else a
                 else @x. F)
            ==> x = y [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "k:B->A"; parse_term "l:B->A"]),6,5,4,8,10;
        (!x.
             (!x'. x' IN t ==> x x' IN s) /\
             (!x'. ~(x' IN t) ==> x x' = (@y. F))
             ==> (!x'.
                      x' IN t'
                      ==> (if h x' IN t then x (h x') else a) IN s)) /\
        (!x y.
             ((!x'. x' IN t ==> x x' IN s) /\
              (!x'. ~(x' IN t) ==> x x' = (@y. F))) /\
             ((!x. x IN t ==> y x IN s) /\
              (!x. ~(x IN t) ==> y x = (@y. F))) /\
             (\c.
                  if c IN t'
                  then if h c IN t then x (h c) else a
                  else @x. F) =
             (\c.
                  if c IN t'
                  then if h c IN t then y (h c) else a
                  else @x. F)
             ==> x = y) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,9,24;
        (!x.
             x IN
             {f | (!x. x IN t ==> f x IN s) /\
                  (!x. ~(x IN t) ==> f x = (@y. F))}
             ==> (\g c.
                      if c IN t'
                      then if h c IN t then g (h c) else a
                      else @x. F)
                 x IN
                 {f | (!x. x IN t' ==> f x IN s) /\
                      (!x. ~(x IN t') ==> f x = (@y. F))}) /\
        (!x y.
             x IN
             {f | (!x. x IN t ==> f x IN s) /\
                  (!x. ~(x IN t) ==> f x = (@y. F))} /\
             y IN
             {f | (!x. x IN t ==> f x IN s) /\
                  (!x. ~(x IN t) ==> f x = (@y. F))} /\
             (\g c.
                  if c IN t'
                  then if h c IN t then g (h c) else a
                  else @x. F)
             x =
             (\g c.
                  if c IN t'
                  then if h c IN t then g (h c) else a
                  else @x. F)
             y
             ==> x = y) [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM])),6,5,4,8,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\g:(B->A) c:C. if c IN t' then if h c IN t then g(h c) else a\n                             else @x:A. F")),6,5,4,8,26;
      (?g. !x. x IN t ==> g (f x) = x)
      ==> (?f.
               (!x.
                    x IN
                    {f | (!x. x IN t ==> f x IN s) /\
                         (!x. ~(x IN t) ==> f x = (@y. F))}
                    ==> f x IN
                        {f | (!x. x IN t' ==> f x IN s) /\
                             (!x. ~(x IN t') ==> f x = (@y. F))}) /\
               (!x y.
                    x IN
                    {f | (!x. x IN t ==> f x IN s) /\
                         (!x. ~(x IN t) ==> f x = (@y. F))} /\
                    y IN
                    {f | (!x. x IN t ==> f x IN s) /\
                         (!x. ~(x IN t) ==> f x = (@y. F))} /\
                    f x = f y
                    ==> x = y)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "h:C->B"))),6,5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]))),6,5,4,27;
    (?x. x IN s) /\
    (?f.
    (!x. x IN t ==> f x IN t') /\
    (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
    ==> (?f.
    (!x.
        x IN
        {f | (!x. x IN t ==> f x IN s) /\
             (!x. ~(x IN t) ==> f x = (@y. F))}
        ==> f x IN
            {f | (!x. x IN t' ==> f x IN s) /\
                 (!x. ~(x IN t') ==> f x = (@y. F))}) /\
    (!x y.
        x IN
        {f | (!x. x IN t ==> f x IN s) /\
             (!x. ~(x IN t) ==> f x = (@y. F))} /\
        y IN
        {f | (!x. x IN t ==> f x IN s) /\
             (!x. ~(x IN t) ==> f x = (@y. F))} /\
        f x = f y
        ==> x = y)) [28] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:A"))
     (X_CHOOSE_THEN (parse_term "f:B->C") STRIP_ASSUME_TAC))),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; exp_c; GSYM MEMBER_NOT_EMPTY]),28;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_LE_EXP = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
        ~(s = {}) /\ s <=_c s' /\ t <=_c t' ==> s ^_c t <=_c s' ^_c t'`,
  ("@binding:Library/card.ml:2698:4:CARD_LE_EXP:0", {miz|!(s:A->bool) (s':B->bool) (t:C->bool) (t':D->bool). (~(s = {}) /\ s <=_c s' /\ t <=_c t' ==> s ^_c t <=_c s' ^_c t')
proof
  let s be A->bool;
  let s' be B->bool;
  let t be C->bool;
  let t' be D->bool;
  assume ~(s = {}) /\ s <=_c s' /\ t <=_c t' [hyp];
qed by (TRANS_TAC CARD_LE_TRANS `(s:A->bool) ^_c (t':D->bool)` THEN ASM_SIMP_TAC [CARD_LE_EXP_RIGHT; CARD_LE_EXP_LEFT]), hyp;
|miz}));;

let CARD_EXP_CONG = Miz3_inline.prove
 (`!s:A->bool s':B->bool t:C->bool t':D->bool.
      s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t'`,
  ("@binding:Library/card.ml:2705:4:CARD_EXP_CONG:0", {miz|(!(s :A->bool).
 (!(s' :B->bool).
  (!(t :C->bool).
   (!(t' :D->bool). s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t')))) [1]
proof
  (!(s :A->bool).
   (!(t :C->bool).
    (!(s' :B->bool).
     (!(t' :D->bool). s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t')))) [2]
  proof
    let s be A->bool;
    let t be C->bool;
    let s' be B->bool;
    let t' be D->bool;
    t' = {} ==> s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t' [3]
    proof
      assume t' = {} [4];
      t = ({} :C->bool)
      ==> s =_c s'
      ==> s ^_c ({} :C->bool) =_c s' ^_c ({} :D->bool) [5]
      proof
        assume t = {} [6];
        assume s =_c s' [7];
        s ^_c ({} :C->bool) =_c {0} /\ {0} =_c s' ^_c ({} :D->bool) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [CARD_EXP_0; ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EXP_0]),4,7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "{0}")),4,7,6,8;
      s =_c s' /\ t = ({} :C->bool)
      ==> s ^_c ({} :C->bool) =_c s' ^_c ({} :D->bool) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_EQ_EMPTY]),4,9;
    ~(t' = {}) ==> s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t' [10]
    proof
      assume ~(t' = {}) [11];
      t = {} ==> s' =_c s /\ t' =_c t ==> s' ^_c t' =_c s ^_c t [12]
      proof
        assume t = {} [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [CARD_EQ_EMPTY]),11,13;
      ~(t = {}) ==> s' =_c s /\ t' =_c t ==> s' ^_c t' =_c s ^_c t [14]
      proof
        assume ~(t = {}) [15];
        s = {} ==> s' =_c s /\ t' =_c t ==> s' ^_c t' =_c s ^_c t [16]
        proof
          assume s = {} [17];
          t' =_c t
          ==> s' = ({} :B->bool)
          ==> ({} :B->bool) ^_c t' =_c ({} :A->bool) ^_c t [18]
          proof
            assume t' =_c t [19];
            assume s' = {} [20];
            ({} :B->bool) ^_c t' =_c
            (if t' = {} then {0} else ({} :num->bool))
            ==> ({} :B->bool) ^_c t' =_c ({} :num->bool) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),11,15,17,20,19;
            ({} :B->bool) ^_c t' =_c ({} :num->bool) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (INST_TYPE [((parse_type "B"), (parse_type "A"))]
     (ISPECL [parse_term "t':D->bool"; parse_term "0"] CARD_EXP_ZERO))),11,15,17,20,19,21;
            ({} :num->bool) =_c ({} :A->bool) ^_c t
            ==> ({} :B->bool) ^_c t' =_c ({} :A->bool) ^_c t [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_EQ_TRANS)),11,15,17,20,19,22;
            ({} :A->bool) ^_c t =_c ({} :num->bool)
            ==> ({} :B->bool) ^_c t' =_c ({} :A->bool) ^_c t [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [CARD_EQ_SYM]),11,15,17,20,19,23;
            ({} :A->bool) ^_c t =_c (if t = {} then {0} else {})
            ==> ({} :B->bool) ^_c t' =_c ({} :A->bool) ^_c t [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,15,17,20,19,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "t:C->bool"; parse_term "0"] CARD_EXP_ZERO)),11,15,17,20,19,25;
          s' = ({} :B->bool) /\ t' =_c t
          ==> ({} :B->bool) ^_c t' =_c ({} :A->bool) ^_c t [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),11,15,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_EQ_EMPTY]),11,15,17,26;
        ~(s = {}) ==> s' =_c s /\ t' =_c t ==> s' ^_c t' =_c s ^_c t [27]
        proof
          assume ~(s = {}) [28];
          s' = {} ==> s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t' [29]
          proof
            assume s' = {} [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_EQ_EMPTY]),11,15,28,30;
          ~(s' = {}) ==> s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t' [31]
          proof
            assume ~(s' = {}) [32];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [CARD_LE_EXP; GSYM CARD_LE_ANTISYM]),11,15,28,32;
          s =_c s' /\ t =_c t' ==> s ^_c t =_c s' ^_c t' [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s':B->bool = {}")),11,15,28,29,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),11,15,28,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),11,15,16,27;
      s' =_c s /\ t' =_c t ==> s' ^_c t' =_c s ^_c t [34]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "t:C->bool = {}")),11,12,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),11,34;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "t':D->bool = {}")),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_EXP_FINITE = Miz3_inline.prove
 (`!s:A->bool t:B->bool. FINITE s /\ FINITE t ==> FINITE(s ^_c t)`,
  ("@binding:Library/card.ml:2727:4:CARD_EXP_FINITE:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> FINITE (s ^_c t))
proof
  let s be A->bool;
  let t be B->bool;
  {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
       (forall x. x IN t ==> (existsunique y. R (x,y)))} SUBSET
  {t' | t' SUBSET t CROSS s} [sufficient7] by (REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN SET_TAC []);
  {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
       (forall x. x IN t ==> (existsunique y. R (x,y)))} <=_c
  {t' | t' SUBSET t CROSS s} [sufficient6] by MATCH_MP_TAC CARD_LE_SUBSET, sufficient7;
  s ^_c t <=_c
  {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
       (forall x. x IN t ==> (existsunique y. R (x,y)))}
  ==> s ^_c t <=_c {t' | t' SUBSET t CROSS s} [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient6;
  s ^_c t =_c
  {R | (forall x y. R (x,y) ==> x IN t /\ y IN s) /\
       (forall x. x IN t ==> (existsunique y. R (x,y)))}
  ==> s ^_c t <=_c {t' | t' SUBSET t CROSS s} [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE)), sufficient5;
  s ^_c t <=_c {t' | t' SUBSET t CROSS s} [sufficient3] by MP_TAC
    (ISPECL [`s:A->bool`; `t:B->bool`]
       CARD_EXP_GRAPH_PAIRED), sufficient4;
  FINITE {t' | t' SUBSET t CROSS s} ==> FINITE (s ^_c t) [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_FINITE), sufficient3;
  FINITE t /\ FINITE s ==> FINITE (s ^_c t) [sufficient] by DISCH_THEN
    ((o) ((o) MP_TAC (MATCH_MP FINITE_POWERSET)) (MATCH_MP FINITE_CROSS)), sufficient2;
qed by ONCE_REWRITE_TAC [CONJ_SYM], sufficient;
|miz}));;

let CARD_EXP_C = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE s /\ FINITE t ==> CARD(s ^_c t) = (CARD s) EXP (CARD t)`,
  ("@binding:Library/card.ml:2738:4:CARD_EXP_C:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> CARD (s ^_c t) = CARD s EXP CARD t)
proof
  (!(s :A->bool).
   FINITE s
   ==> (!(t :B->bool). FINITE t ==> CARD (s ^_c t) = CARD s EXP CARD t)) [sufficient]
  proof
    let s be A->bool;
    assume FINITE s [hyp];
    (CARD :((B->A)->bool)->num) (s ^_c {}) = 1 /\
    (forall x t.
         (CARD :((B->A)->bool)->num) (s ^_c t) = CARD s EXP CARD t /\
         ~(x IN t) /\
         FINITE t
         ==> (CARD :((B->A)->bool)->num) (s ^_c (x INSERT t)) =
             CARD s * CARD s EXP CARD t) [sufficient3]
    proof
      thus (CARD :((B->A)->bool)->num) (s ^_c {}) = 1
      proof
        FINITE {0} /\ s ^_c ({} :B->bool) =_c {0} [sufficient18] by SIMP_TAC [CARD_EXP_0; FINITE_SING];
        (CARD :((B->A)->bool)->num) (s ^_c {}) = CARD {0} [sufficient17] by MATCH_MP_TAC CARD_EQ_CARD_IMP, sufficient18;
      qed by ONCE_REWRITE_TAC [GSYM (ISPEC `0` CARD_SING)], sufficient17;
      thus forall x (t :B->bool).
          CARD (s ^_c (t :B->bool)) = CARD s EXP CARD (t :B->bool) /\
          ~(x IN (t :B->bool)) /\
          FINITE (t :B->bool)
          ==> CARD (s ^_c (x INSERT (t :B->bool))) =
              CARD s * CARD s EXP CARD (t :B->bool)
      proof
        now [sufficient4]
          let b be B;
          let t be B->bool;
          thus CARD (s ^_c t) = CARD s EXP CARD t /\ ~(b IN t) /\ FINITE t
          ==> CARD (s ^_c (b INSERT t)) = CARD s * CARD s EXP CARD t
          proof
            assume CARD (s ^_c t) = CARD s EXP CARD t /\ ~(b IN t) /\ FINITE t [hyp2];
            CARD (s ^_c (b INSERT t)) = CARD (s ^_c ({b} +_c t)) /\
            CARD (s ^_c ({b} +_c t)) = CARD s * CARD s EXP CARD t [sufficient5]
            proof
              thus CARD (s ^_c (b INSERT t)) = CARD (s ^_c ({b} +_c t))
              proof
                SUC (CARD t) = 1 + CARD t [sufficient16] by ARITH_TAC, hyp, hyp2;
                b INSERT t =_c {b} +_c t [sufficient15] by ASM_SIMP_TAC
                  [CARD_EQ_CARD;
                  FINITE_INSERT;
                  CARD_ADD_FINITE;
                  FINITE_EMPTY;
                  CARD_ADD_C;
                  CARD_SING;
                  CARD_CLAUSES], hyp, hyp2, sufficient16;
                s =_c s /\ b INSERT t =_c {b} +_c t [sufficient14] by REWRITE_TAC [CARD_EQ_REFL], sufficient15;
                s ^_c (b INSERT t) =_c s ^_c ({b} +_c t) [sufficient13] by MATCH_MP_TAC CARD_EXP_CONG, sufficient14;
                FINITE (s ^_c ({b} +_c t)) /\ s ^_c (b INSERT t) =_c s ^_c ({b} +_c t) [sufficient12] by ASM_SIMP_TAC [CARD_EXP_FINITE; CARD_ADD_FINITE; FINITE_SING], hyp, hyp2, sufficient13;
              qed by MATCH_MP_TAC CARD_EQ_CARD_IMP, sufficient12;
              thus CARD (s ^_c ({b} +_c t)) = CARD s * CARD s EXP CARD t
              proof
                CARD (s ^_c ({b} +_c t)) = CARD (s ^_c {b} *_c s ^_c t) /\
                CARD (s ^_c {b} *_c s ^_c t) = CARD s * CARD s EXP CARD t [sufficient6]
                proof
                  thus CARD (s ^_c ({b} +_c t)) = CARD (s ^_c {b} *_c s ^_c t)
                  proof
                    FINITE (s ^_c {b} *_c s ^_c t) /\
                    s ^_c ({b} +_c t) =_c s ^_c {b} *_c s ^_c t [sufficient11] by (REWRITE_TAC [CARD_EXP_ADD] THEN ASM_SIMP_TAC [CARD_EXP_FINITE; CARD_MUL_FINITE; FINITE_SING]), hyp, hyp2;
                  qed by MATCH_MP_TAC CARD_EQ_CARD_IMP, sufficient11;
                  thus CARD (s ^_c {b} *_c s ^_c t) = CARD s * CARD s EXP CARD t
                  proof
                    FINITE s /\ s ^_c {b} =_c s [sufficient10] by ASM_SIMP_TAC [CARD_EXP_SING], hyp;
                    CARD (s ^_c {b}) = CARD s [sufficient9] by MATCH_MP_TAC CARD_EQ_CARD_IMP, sufficient10;
                    (*) (CARD (s ^_c {b})) = (*) (CARD s) [sufficient8] by AP_TERM_TAC, sufficient9;
                    CARD (s ^_c {b}) * CARD s EXP CARD t = CARD s * CARD s EXP CARD t [sufficient7] by AP_THM_TAC, hyp, hyp2, sufficient8;
                  qed by ASM_SIMP_TAC [CARD_MUL_C; CARD_EXP_FINITE; FINITE_SING], hyp, hyp2, sufficient7;
                end;
              qed by TRANS_TAC EQ_TRANS
                `CARD(((s:A->bool) ^_c {b:B}) *_c (s ^_c (t:B->bool)))`, hyp, hyp2, sufficient6;
            end;
          qed by TRANS_TAC EQ_TRANS
            `CARD((s:A->bool) ^_c ({b:B} +_c (t:B->bool)))`, hyp, hyp2, sufficient5;
        end;
      qed by MAP_EVERY X_GEN_TAC [`b:B`; `t:B->bool`], hyp, sufficient4;
    end;
    CARD (s ^_c ({} :B->bool)) = CARD s EXP CARD ({} :B->bool) /\
    (!(x :B).
     forall t.
         CARD (s ^_c t) = CARD s EXP CARD t /\ ~(x IN t) /\ FINITE t
         ==> CARD (s ^_c (x INSERT t)) = CARD s EXP CARD (x INSERT t)) [sufficient2] by ASM_SIMP_TAC [CARD_CLAUSES; EXP], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let CARD_EXP_POWERSET = Miz3_inline.prove
 (`!s:A->bool. (:bool) ^_c s =_c {t | t SUBSET s}`,
  ("@binding:Library/card.ml:2766:4:CARD_EXP_POWERSET:0", {miz|!(s:A->bool). ((:bool) ^_c s =_c {t | t SUBSET s})
proof
  let s be A->bool;
  (forall x.
       x IN {f | forall x. ~(x IN s) ==> (f x <=> (@y. false))}
       ==> (\P. {x | x IN s /\ P x}) x IN {t | t SUBSET s} /\
           (\t x. if x IN s then x IN t else @b. false)
           ((\P. {x | x IN s /\ P x}) x) =
           x) /\
  (forall y.
       y IN {t | t SUBSET s}
       ==> (\t x. if x IN s then x IN t else @b. false) y IN
           {f | forall x. ~(x IN s) ==> (f x <=> (@y. false))} /\
           (\P. {x | x IN s /\ P x})
           ((\t x. if x IN s then x IN t else @b. false) y) =
           y) [sufficient2] by (SIMP_TAC [IN_ELIM_THM] THEN SET_TAC []);
  exists f g.
      (forall x.
           x IN {f | forall x. ~(x IN s) ==> (f x <=> (@y. false))}
           ==> f x IN {t | t SUBSET s} /\ g (f x) = x) /\
      (forall y.
           y IN {t | t SUBSET s}
           ==> g y IN {f | forall x. ~(x IN s) ==> (f x <=> (@y. false))} /\
               f (g y) = y) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\P:A->bool. {x | x IN s /\ P x}`;
    `\t x:A. if x IN s then x IN t else @b. F`], sufficient2;
qed by REWRITE_TAC [exp_c; EQ_C_BIJECTIONS; IN_UNIV], sufficient;
|miz}));;

let CARD_EXP_CANTOR = Miz3_inline.prove
 (`!s:A->bool. s <_c (:bool) ^_c s`,
  ("@binding:Library/card.ml:2774:4:CARD_EXP_CANTOR:0", {miz|!(s:A->bool). (s <_c (:bool) ^_c s)
proof
  let s be A->bool;
  {t | t SUBSET s} =_c (:bool) ^_c s [sufficient3] by (ONCE_REWRITE_TAC [CARD_EQ_SYM] THEN REWRITE_TAC [CARD_EXP_POWERSET]);
  {t | t SUBSET s} <=_c (:bool) ^_c s [sufficient2] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient3;
  s <_c {t | t SUBSET s} /\ {t | t SUBSET s} <=_c (:bool) ^_c s [sufficient] by REWRITE_TAC [CANTOR_THM], sufficient2;
qed by TRANS_TAC CARD_LTE_TRANS `{t:A->bool | t SUBSET s}`, sufficient;
|miz}));;

let CARD_EXP_ABSORB = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        INFINITE t /\ (:bool) <=_c s /\ s <=_c (:bool) ^_c t
        ==> s ^_c t =_c (:bool) ^_c t`,
  ("@binding:Library/card.ml:2782:4:CARD_EXP_ABSORB:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE t /\ (:bool) <=_c s /\ s <=_c (:bool) ^_c t
==> s ^_c t =_c (:bool) ^_c t)
proof
  let s be A->bool;
  let t be B->bool;
  assume INFINITE t /\ (:bool) <=_c s /\ s <=_c (:bool) ^_c t [hyp];
  (:bool) =_c (:bool) /\ t *_c t =_c t [sufficient8] by ASM_SIMP_TAC [CARD_SQUARE_INFINITE; CARD_EQ_REFL], hyp;
  (:bool) ^_c (t *_c t) =_c (:bool) ^_c t [sufficient7] by MATCH_MP_TAC CARD_EXP_CONG, sufficient8;
  (:bool) ^_c t ^_c t =_c (:bool) ^_c (t *_c t) /\
  (:bool) ^_c (t *_c t) =_c (:bool) ^_c t [sufficient6] by SIMP_TAC [ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EXP_MUL], hyp, sufficient7;
  (:bool) ^_c t ^_c t =_c (:bool) ^_c t [sufficient5] by TRANS_TAC CARD_EQ_TRANS `(:bool) ^_c ((t:B->bool) *_c t)`, hyp, sufficient6;
  (:bool) ^_c t ^_c t <=_c (:bool) ^_c t [sufficient4] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient5;
  s ^_c t <=_c (:bool) ^_c t ^_c t /\
  (:bool) ^_c t ^_c t <=_c (:bool) ^_c t [sufficient3] by ASM_SIMP_TAC [CARD_LE_EXP_LEFT], hyp, sufficient4;
  s ^_c t <=_c (:bool) ^_c t [sufficient2] by TRANS_TAC CARD_LE_TRANS `((:bool) ^_c t) ^_c (t:B->bool)`, hyp, sufficient3;
  s ^_c t <=_c (:bool) ^_c t /\ (:bool) ^_c t <=_c s ^_c t [sufficient] by ASM_SIMP_TAC [CARD_LE_EXP_LEFT; CARD_LE_REFL], hyp, sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EXP_LE_REAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s <=_c (:real) /\ COUNTABLE t ==> s ^_c t <=_c (:real)`,
  ("@binding:Library/card.ml:2795:4:CARD_EXP_LE_REAL:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  s <=_c (:real) /\ COUNTABLE t ==> s ^_c t <=_c (:real))) [1]
proof
  (!(s :A->bool).
   (!(t :B->bool).
    t <=_c (:num) ==> s <=_c (:real) ==> s ^_c t <=_c (:real))) [2]
  proof
    let s be A->bool;
    let t be B->bool;
    assume t <=_c (:num) [3];
    assume s <=_c (:real) [4];
    s = {} ==> s ^_c t <=_c (:real) [5]
    proof
      assume s = {} [6];
      (!(c :C).
       ({} :A->bool) ^_c t =_c (if t = {} then {c} else {})
       ==> ({} :A->bool) ^_c t <=_c (:real)) [7]
      proof
        let c be C;
        t = {} ==> {c} <=_c (:real) [8]
        proof
          assume t = {} [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [CARD_EMPTY_LE; CARD_SING_LE; UNIV_NOT_EMPTY]),4,3,6,9;
        ~(t = {}) ==> ({} :C->bool) <=_c (:real) [10]
        proof
          assume ~(t = {}) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [CARD_EMPTY_LE; CARD_SING_LE; UNIV_NOT_EMPTY]),4,3,6,11;
        (if t = {} then {c} else {}) <=_c (:real) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,3,6,8,10;
        ({} :A->bool) ^_c t <=_c (if t = {} then {c} else {})
        ==> ({} :A->bool) ^_c t <=_c (:real) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)),4,3,6,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE))),4,3,6,13;
      ({} :A->bool) ^_c t <=_c (:real) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand CARD_EXP_ZERO)) lhand) snd)),4,3,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,14;
    ~(s = {}) ==> s ^_c t <=_c (:real) [15]
    proof
      assume ~(s = {}) [16];
      (:real) <=_c (:bool) ^_c (:num) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [CARD_EXP_UNIV; CARD_EQ_IMP_LE; CARD_EQ_REAL]),4,3,16;
      s <=_c (:real) /\ (:real) <=_c (:bool) ^_c (:num) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,16,17;
      s <=_c (:bool) ^_c (:num) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:real)")),4,3,16,18;
      ~(s = {}) /\ s <=_c (:bool) ^_c (:num) /\ t <=_c (:num) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,16,19;
      s ^_c t <=_c (:bool) ^_c (:num) ^_c (:num) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_EXP),4,3,16,20;
      s ^_c t <=_c (:num->num->bool) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_EXP_UNIV]),4,3,16,21;
      (:num#num) =_c (:num) [23]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [GSYM MUL_C_UNIV; CARD_SQUARE_NUM]),4,3,16;
      (:num) =_c (:num#num) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,3,16,23;
      (:num) =_c (:num#num) /\ (:bool) =_c (:bool) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARD_EQ_REFL]),4,3,16,24;
      (:num->bool) =_c (:num#num->bool) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_FUNSPACE_CONG),4,3,16,25;
      (:real) =_c (:num->bool) /\ (:num->bool) =_c (:num#num->bool) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARD_EQ_REAL]),4,3,16,26;
      (:real) =_c (:num#num->bool) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(:num->bool)")),4,3,16,27;
      (:num#num->bool) =_c (:real) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,3,16,28;
      (:num#num->bool) <=_c (:real) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),4,3,16,29;
      (:num->num->bool) <=_c (:num#num->bool) /\
      (:num#num->bool) <=_c (:real) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [CARD_FUNSPACE_CURRY; CARD_EQ_IMP_LE]),4,3,16,30;
      (:num->num->bool) <=_c (:real) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num#num->bool)")),4,3,16,31;
      s ^_c t <=_c (:num->num->bool) /\ (:num->num->bool) <=_c (:real) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,16,22,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num->num->bool)")),4,3,16,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,3,5,15;
  (!(s :A->bool).
   (!(t :B->bool).
    s <=_c (:real) /\ t <=_c (:num) ==> s ^_c t <=_c (:real))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNTABLE; ge_c]),34;
|miz}));;

let CARD_EXP_EQ_REAL = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE s /\ ~(s = {}) ==> (:real) ^_c s =_c (:real)`,
  ("@binding:Library/card.ml:2819:4:CARD_EXP_EQ_REAL:0", {miz|!(s:A->bool). (COUNTABLE s /\ ~(s = {}) ==> (:real) ^_c s =_c (:real))
proof
  let s be A->bool;
  assume COUNTABLE s /\ ~(s = {}) [hyp];
  now [sufficient3]
    let a be A;
    thus (:real) <=_c (:real) ^_c {a} /\ (:real) ^_c {a} <=_c (:real) ^_c s
    proof
      ~((:real) = {}) /\ (:real) <=_c (:real) /\ {a} <=_c s [sufficient5] by ASM_REWRITE_TAC [UNIV_NOT_EMPTY; CARD_LE_REFL; CARD_SING_LE], hyp;
      (:real) ^_c {a} <=_c (:real) ^_c s [sufficient4] by MATCH_MP_TAC CARD_LE_EXP, sufficient5;
    qed by SIMP_TAC [ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EXP_SING; CARD_EQ_IMP_LE], hyp, sufficient4;
  end;
  (:real) <=_c (:real) ^_c s [sufficient2] by TRANS_TAC CARD_LE_TRANS `(:real) ^_c {a:A}`, hyp, sufficient3;
  (:real) ^_c s <=_c (:real) /\ (:real) <=_c (:real) ^_c s [sufficient] by ASM_SIMP_TAC [CARD_EXP_LE_REAL; CARD_LE_REFL], hyp, sufficient2;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_RESTRICTED_POWERSET,CARD_EQ_LIMITED_POWERSET = ((Miz3_inline.theorem "@binding:Library/card.ml:2828:4:CARD_EQ_RESTRICTED_POWERSET:0" {miz|(!(s :A->bool).
 (!(t :B->bool).
  INFINITE s
  ==> {k | k SUBSET s /\ k =_c t} =_c
      (if t <=_c s then s ^_c t else {}))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool).
    (INFINITE s
     ==> {k | k SUBSET s /\ k =_c t} =_c
         (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
     ==> (if t <=_c s
          then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
          else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    INFINITE s
    ==> (INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
    ==> (if t <=_c s
     then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
     else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)) [3]
    proof
      assume INFINITE s [4];
      t <=_c s
      ==> {k | k SUBSET s /\ k =_c t} =_c s ^_c t /\
          (if T
           then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
           else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [5]
      proof
        assume t <=_c s [6];
        {k | k SUBSET s /\ k =_c t} SUBSET {k | k SUBSET s /\ k <=_c t} [7]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM; CARD_EQ_IMP_LE]),4,6;
        {k | k SUBSET s /\ k =_c t} <=_c {k | k SUBSET s /\ k <=_c t} [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,7;
        t = {} ==> {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [9]
        proof
          assume t = {} [10];
          s ^_c ({} :B->bool) =_c {({} :A->bool)} [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [CARD_EXP_0]),4,6,10;
          {({} :A->bool)} <=_c s ^_c ({} :B->bool) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EQ_IMP_LE)),4,6,10,11;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [CARD_LE_EMPTY;
  SING_GSPEC;
  SET_RULE (parse_term "k SUBSET s /\\ k = {} <=> k = {}")]),4,6,10,12;
        ~(t = {}) ==> {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [13]
        proof
          assume ~(t = {}) [14];
          !k.
              k SUBSET s /\ k <=_c t
              ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [15]
          proof
            let k be A->bool;
            k = {}
            ==> k SUBSET s /\ k <=_c t
            ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [16]
            proof
              assume k = {} [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_EMPTY_LE]),4,6,14,17;
            ~(k = {})
            ==> k SUBSET s /\ k <=_c t
            ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [18]
            proof
              assume ~(k = {}) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_EMPTY_LE]),4,6,14,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:A->bool = {}")),4,6,14,16,18;
          !x.
              x SUBSET s /\ x <=_c t
              ==> x = {} \/ x SUBSET s /\ ~(x = {}) /\ x <=_c t [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "k:A->bool")),4,6,14,15;
          !x.
              x IN {k | k SUBSET s /\ k <=_c t}
              ==> x IN
                  {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_UNION; IN_SING]),4,6,14,20;
          {k | k SUBSET s /\ k <=_c t} SUBSET
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [SUBSET]),4,6,14,21;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,14,22;
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
          ==> {({} :A->bool)} <=_c
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [24]
          proof
            assume INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [25];
            FINITE {({} :A->bool)} /\
            INFINITE
            {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [FINITE_SING]),4,6,14,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_FINITE_INFINITE),4,6,14,25,26;
          !x. x IN s ==> {x} SUBSET s /\ ~({x} = {}) /\ {x} <=_c t [27]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SING_SUBSET; NOT_INSERT_EMPTY; CARD_SING_LE]),6,14;
          (!x.
               x IN s
               ==> (\x. {x}) x IN
                   {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}) /\
          (!x y.
               x IN s /\ y IN s /\ (\x. {x}) x = (\x. {x}) y ==> x = y) [28]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SET_RULE (parse_term "{a} = {b} <=> a = b"); IN_ELIM_THM])),6,14,27;
          ?f.
              (!x.
                   x IN s
                   ==> f x IN {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}) /\
              (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x:A. {x}")),6,14,28;
          s <=_c {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [30]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [le_c]),6,14,29;
          INFINITE s
          ==> INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_INFINITE)),6,14,30;
          INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "INFINITE(s:A->bool)")),4,6,14,31;
          (INFINITE
           {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
           ==> {({} :A->bool)} <=_c
               {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}) /\
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,24,32;
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} /\
          {({} :A->bool)} <=_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),4,6,14,33;
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} =_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD_ABSORB_LEFT),4,6,14,34;
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),4,6,14,35;
          {({} :A->bool)} UNION
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
          ==> {({} :A->bool)} UNION
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)),4,6,14,36;
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand UNION_LE_ADD_C)) lhand) snd)),4,6,14,37;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} /\
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,23,38;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term
     "{{}} UNION\n      {k:A->bool | k SUBSET s /\\ ~(k = {}) /\\ k <=_c (t:B->bool)}")),4,6,14,39;
          !k.
              k SUBSET s
              ==> ~(k = {})
              ==> (?f. IMAGE f t = k)
              ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [41]
          proof
            let k be A->bool;
            k SUBSET s
            ==> ~(k = {})
            ==> (?f. IMAGE f t = k)
            ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [42]
            proof
              assume k SUBSET s [43];
              ~(k = {})
              ==> (?f. IMAGE f t = k)
              ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [44]
              proof
                assume ~(k = {}) [45];
                !f.
                    ~(IMAGE f t = {})
                    ==> IMAGE f t SUBSET s
                    ==> (?y.
                             y IN s ^_c t /\
                             (\f. IMAGE f t) y = IMAGE f t) [46]
                proof
                  let f be B->A;
                  assume ~(IMAGE f t = {}) [47];
                  assume IMAGE f t SUBSET s [48];
                  (!x. x IN t ==> f x IN s) /\
                  IMAGE (\y. if y IN t then f y else @y. F) t =
                  IMAGE f t [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,14,48,47;
                  (\y. if y IN t then f y else @y. F) IN s ^_c t /\
                  (\f. IMAGE f t) (\y. if y IN t then f y else @y. F) =
                  IMAGE f t [50]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [exp_c; IN_ELIM_THM])),4,6,14,48,47,49;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\y. if y IN t then (f:B->A) y else @y. F"))),4,6,14,48,47,50;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:B->A") ((o) SUBST_ALL_TAC SYM)))),4,6,14,43,45,46;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC)),4,6,14,43,44;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC)),4,6,14,42;
          ?g.
              !k.
                  k SUBSET s
                  ==> ~(k = {})
                  ==> (?f. IMAGE f t = k)
                  ==> (?y. y IN s ^_c t /\ g y = k) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\f:B->A. IMAGE f t")),4,6,14,41;
          ?g.
              !x.
                  x IN {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}
                  ==> (?y. y IN s ^_c t /\ g y = x) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FORALL_IN_GSPEC; IMP_CONJ; LE_C_IMAGE]),4,6,14,51;
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c s ^_c t [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [LE_C]),4,6,14,52;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} /\
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c s ^_c t [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,40,53;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "{k:A->bool | k SUBSET s /\\ ~(k = {}) /\\ k <=_c (t:B->bool)}")),4,6,14,54;
        {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [55]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t:B->bool = {}")),4,6,9,13;
        !R.
            (!x y. R (x,y) ==> x IN t /\ y IN s) /\
            (!x. x IN t ==> (?!y. R (x,y)))
            ==> (!x.
                     x IN R
                     ==> (?x' y. (x' IN t /\ y IN s) /\ x = x',y)) /\
                R =_c t [56]
        proof
          let R be B#A->bool;
          !p1 p2.
              p1,p2 IN R
              ==> (!x. x IN t ==> (?!y. R (x,y)))
              ==> (!x y. R (x,y) ==> x IN t /\ y IN s)
              ==> (?x y. (x IN t /\ y IN s) /\ p1,p2 = x,y) [57]
          proof
            let p1 be B;
            let p2 be A;
            assume p1,p2 IN R [58];
            assume !x. x IN t ==> (?!y. R (x,y)) [59];
            assume !x y. R (x,y) ==> x IN t /\ y IN s [60];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),4,6,60,59,58;
          (!x. x IN t ==> (?!y. R (x,y)))
          ==> (!x y. R (x,y) ==> x IN t /\ y IN s)
          ==> R =_c t [61]
          proof
            assume !x. x IN t ==> (?!y. R (x,y)) [62];
            assume !x y. R (x,y) ==> x IN t /\ y IN s [63];
            (!p1 p2. p1,p2 IN R ==> p1 IN t) /\
            (!y.
                 y IN t
                 ==> (?p1 p2. p1,p2 IN R /\ p1 = y) /\
                     (!p1 p2 p1' p2'.
                          (p1,p2 IN R /\ p1 = y) /\
                          p1',p2' IN R /\
                          p1' = y
                          ==> p1,p2 = p1',p2')) [64]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PAIR_EQ; IN]),4,6,63,62;
            (!x. x IN R ==> FST x IN t) /\
            (!y. y IN t ==> (?!x. x IN R /\ FST x = y)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_DEF; FORALL_PAIR_THM; EXISTS_PAIR_THM]),4,6,63,62,64;
            ?f.
                (!x. x IN R ==> f x IN t) /\
                (!y. y IN t ==> (?!x. x IN R /\ f x = y)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "FST:B#A->B")),4,6,63,62,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [eq_c]),4,6,63,62,66;
          (!x y. R (x,y) ==> x IN t /\ y IN s) /\
          (!x. x IN t ==> (?!y. R (x,y)))
          ==> (!p1 p2.
                   p1,p2 IN R
                   ==> (?x y. (x IN t /\ y IN s) /\ p1,p2 = x,y)) /\
              R =_c t [67]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,6,57,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,6,67;
        !x.
            (!x' y. x (x',y) ==> x' IN t /\ y IN s) /\
            (!x'. x' IN t ==> (?!y. x (x',y)))
            ==> (!x'.
                     x' IN x ==> (?x y. (x IN t /\ y IN s) /\ x' = x,y)) /\
                x =_c t [68]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "R:B#A->bool")),4,6,56;
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))} SUBSET
        {k | k SUBSET t *_c s /\ k =_c t} [69]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; mul_c; IN_ELIM_THM]),4,6,68;
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))} <=_c
        {k | k SUBSET t *_c s /\ k =_c t} [70]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,69;
        s ^_c t <=_c
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))}
        ==> s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [71]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)),4,6,70;
        s ^_c t =_c
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))}
        ==> s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [72]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE))),4,6,71;
        s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [73] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "s:A->bool"; parse_term "t:B->bool"]
     CARD_EXP_GRAPH_PAIRED)),4,6,72;
        t *_c s <=_c s [74]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [CARD_MUL_ABSORB_LE]),4,6;
        !p.
            (!x y. x IN t *_c s /\ y IN t *_c s /\ p x = p y ==> x = y)
            ==> (!x. x IN t *_c s ==> p x IN s)
            ==> (?f.
                     (!x.
                          x IN {k | k SUBSET t *_c s /\ k =_c t}
                          ==> f x IN {k | k SUBSET s /\ k =_c t}) /\
                     (!x y.
                          x IN {k | k SUBSET t *_c s /\ k =_c t} /\
                          y IN {k | k SUBSET t *_c s /\ k =_c t} /\
                          f x = f y
                          ==> x = y)) [75]
        proof
          let p be B#A->A;
          assume !x y.
                     x IN t *_c s /\ y IN t *_c s /\ p x = p y
                     ==> x = y [76];
          assume !x. x IN t *_c s ==> p x IN s [77];
          !u.
              u SUBSET t *_c s /\ u =_c t
              ==> IMAGE p u SUBSET s /\ IMAGE p u =_c t [78]
          proof
            let u be B#A->bool;
            u =_c t ==> u SUBSET t *_c s ==> IMAGE p u SUBSET s [79]
            proof
              assume u =_c t [80];
              assume u SUBSET t *_c s [81];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76,81,80;
            u =_c t ==> u SUBSET t *_c s ==> IMAGE p u =_c t [82]
            proof
              assume u =_c t [83];
              assume u SUBSET t *_c s [84];
              !x y. x IN u /\ y IN u /\ p x = p y ==> x = y [85]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76,84,83;
              IMAGE p u =_c u [86]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMAGE),4,6,77,76,84,83,85;
              IMAGE p u =_c u /\ u =_c t [87]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,6,77,76,84,83,86;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "u:B#A->bool")),4,6,77,76,84,83,87;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,77,76,79,82;
          !x.
              x SUBSET t *_c s /\ x =_c t
              ==> IMAGE p x SUBSET s /\ IMAGE p x =_c t [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:B#A->bool")),4,6,77,76,78;
          !x y.
              (x SUBSET t *_c s /\ x =_c t) /\
              (y SUBSET t *_c s /\ y =_c t) /\
              IMAGE p x = IMAGE p y
              ==> x = y [89]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76;
          (!x.
               x SUBSET t *_c s /\ x =_c t
               ==> IMAGE p x SUBSET s /\ IMAGE p x =_c t) /\
          (!x y.
               (x SUBSET t *_c s /\ x =_c t) /\
               (y SUBSET t *_c s /\ y =_c t) /\
               IMAGE p x = IMAGE p y
               ==> x = y) [90]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,6,77,76,88,89;
          (!x.
               x IN {k | k SUBSET t *_c s /\ k =_c t}
               ==> IMAGE p x IN {k | k SUBSET s /\ k =_c t}) /\
          (!x y.
               x IN {k | k SUBSET t *_c s /\ k =_c t} /\
               y IN {k | k SUBSET t *_c s /\ k =_c t} /\
               IMAGE p x = IMAGE p y
               ==> x = y) [91]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,6,77,76,90;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (p:B#A->A)")),4,6,77,76,91;
        (?f.
             (!x. x IN t *_c s ==> f x IN s) /\
             (!x y.
                  x IN t *_c s /\ y IN t *_c s /\ f x = f y ==> x = y))
        ==> (?f.
                 (!x.
                      x IN {k | k SUBSET t *_c s /\ k =_c t}
                      ==> f x IN {k | k SUBSET s /\ k =_c t}) /\
                 (!x y.
                      x IN {k | k SUBSET t *_c s /\ k =_c t} /\
                      y IN {k | k SUBSET t *_c s /\ k =_c t} /\
                      f x = f y
                      ==> x = y)) [92]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:B#A->A") STRIP_ASSUME_TAC)),4,6,75;
        t *_c s <=_c s
        ==> {k | k SUBSET t *_c s /\ k =_c t} <=_c
            {k | k SUBSET s /\ k =_c t} [93]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [le_c]),4,6,92;
        {k | k SUBSET t *_c s /\ k =_c t} <=_c
        {k | k SUBSET s /\ k =_c t} [94]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(t:B->bool) *_c (s:A->bool) <=_c s") MP_TAC),4,6,74,93;
        s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} /\
        {k | k SUBSET t *_c s /\ k =_c t} <=_c
        {k | k SUBSET s /\ k =_c t} [95]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,73,94;
        s ^_c t <=_c {k | k SUBSET s /\ k =_c t} [96]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "{k | k SUBSET ((t:B->bool) *_c (s:A->bool)) /\\ k =_c t}")),4,6,95;
        {k | k SUBSET s /\ k =_c t} <=_c {k | k SUBSET s /\ k <=_c t} /\
        {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t /\
        s ^_c t <=_c {k | k SUBSET s /\ k =_c t} [97]
          by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC),4,6,8,55,96;
        {k | k SUBSET s /\ k =_c t} =_c s ^_c t /\
        {k | k SUBSET s /\ k <=_c t} =_c s ^_c t [98]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!s:A->bool t:B->bool u:C->bool.\\n          s <=_c t /\\\\ t <=_c u /\\\\ u <=_c s\\n          ==> s =_c u /\\\\ t =_c u\"),\n      (then_\n         (thenl_ (then_ (SIMP_TAC [GSYM CARD_LE_ANTISYM]) (REPEAT STRIP_TAC))\n            [TRANS_TAC CARD_LE_TRANS (parse_term \"t:B->bool\");\n            TRANS_TAC CARD_LE_TRANS (parse_term \"s:A->bool\")])\n         (ASM_SIMP_TAC []))) in\nMATCH_MP_TAC lemma"),4,6,97;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,98;
      ~(t <=_c s)
      ==> {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) /\
          (if F
           then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
           else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [99]
      proof
        assume ~(t <=_c s) [100];
        !k. ~(k SUBSET s /\ k =_c t) [101]
        proof
          let k be A->bool;
          k =_c t ==> k SUBSET s ==> t <=_c s [102]
          proof
            assume k =_c t [103];
            assume k SUBSET s [104];
            t =_c k [105]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,104,103,103;
            t <=_c k [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),4,104,103,105;
            t <=_c k /\ k <=_c s [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),4,104,103,106;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "k:A->bool")),4,104,103,107;
          k SUBSET s /\ k =_c t ==> t <=_c s [108]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,102;
          ~(t <=_c s) ==> ~(k SUBSET s /\ k =_c t) [109]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONTRAPOS_THM]),4,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),4,100,109;
        !x. ~(x SUBSET s /\ x =_c t) [110]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "k:A->bool")),4,100,101;
        {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) [111]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM]),4,100,110;
        !k. k SUBSET s ==> k <=_c t [112]
        proof
          let k be A->bool;
          k SUBSET s ==> k <=_c t [113]
          proof
            assume k SUBSET s [114];
            s <=_c t [115]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CARD_LE_TOTAL]),4,100,114;
            k <=_c s /\ s <=_c t [116]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),4,100,114,115;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "s:A->bool")),4,100,114,116;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,100,113;
        {k | k SUBSET s /\ k <=_c t} = {k | k SUBSET s} [117]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | P x} <=> !x. P x ==> Q x")]),4,100,112;
        {k | k SUBSET s /\ k <=_c t} =_c {k | k SUBSET s} [118]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_EQ_REFL_IMP),4,100,117;
        {k | k SUBSET s /\ k <=_c t} =_c {k | k SUBSET s} /\
        {k | k SUBSET s} =_c (:bool) ^_c s [119]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EXP_POWERSET]),4,100,118;
        {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s [120]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "{k:A->bool | k SUBSET s}")),4,100,119;
        {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) /\
        {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s [121]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,100,111,120;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,100,121;
      {k | k SUBSET s /\ k =_c t} =_c
      (if t <=_c s then s ^_c t else {}) /\
      (if t <=_c s
       then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
       else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [122]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,99;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,122;
    ~INFINITE s
    ==> (INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
    ==> (if t <=_c s
     then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
     else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)) [123]
    proof
      assume ~INFINITE s [124];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),124;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "INFINITE(s:A->bool)")),3,123;
  (!(s :A->bool).
   (!(t :B->bool).
    (INFINITE s
     ==> {k | k SUBSET s /\ k =_c t} =_c
         (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
     ==> (if t <=_c s
          then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
          else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)))) [125]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(s :A->bool).
   (!(t :B->bool).
    INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c
        (if t <=_c s then s ^_c t else {}))) /\
  (!(s :A->bool).
   (!(t :B->bool).
    INFINITE s
    ==> (if t <=_c s
         then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
         else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s))) [126]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),125;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!s:A->bool t:B->bool.\n        INFINITE s\n        ==> { k | k SUBSET s /\\ k =_c t} =_c\n            (if t <=_c s then s ^_c t else {})) /\\\n   (!s:A->bool t:B->bool.\n        INFINITE s\n        ==> if t <=_c s then { k | k SUBSET s /\\ k <=_c t} =_c s ^_c t\n            else { k | k SUBSET s /\\ k <=_c t} =_c (:bool) ^_c s)") (ACCEPT_TAC o CONJUNCT1)),126;
|miz}),(Miz3_inline.theorem "@binding:Library/card.ml:2828:32:CARD_EQ_LIMITED_POWERSET:0" {miz|(!(s :A->bool).
 (!(t :B->bool).
  INFINITE s
  ==> (if t <=_c s
       then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
       else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s))) [1]
proof
  (!(t :B->bool).
   (!(s :A->bool).
    (INFINITE s
     ==> {k | k SUBSET s /\ k =_c t} =_c
         (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
     ==> (if t <=_c s
          then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
          else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)))) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    INFINITE s
    ==> (INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
    ==> (if t <=_c s
     then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
     else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)) [3]
    proof
      assume INFINITE s [4];
      t <=_c s
      ==> {k | k SUBSET s /\ k =_c t} =_c s ^_c t /\
          (if T
           then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
           else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [5]
      proof
        assume t <=_c s [6];
        {k | k SUBSET s /\ k =_c t} SUBSET {k | k SUBSET s /\ k <=_c t} [7]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM; CARD_EQ_IMP_LE]),4,6;
        {k | k SUBSET s /\ k =_c t} <=_c {k | k SUBSET s /\ k <=_c t} [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,7;
        t = {} ==> {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [9]
        proof
          assume t = {} [10];
          s ^_c ({} :B->bool) =_c {({} :A->bool)} [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [CARD_EXP_0]),4,6,10;
          {({} :A->bool)} <=_c s ^_c ({} :B->bool) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EQ_IMP_LE)),4,6,10,11;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [CARD_LE_EMPTY;
  SING_GSPEC;
  SET_RULE (parse_term "k SUBSET s /\\ k = {} <=> k = {}")]),4,6,10,12;
        ~(t = {}) ==> {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [13]
        proof
          assume ~(t = {}) [14];
          !k.
              k SUBSET s /\ k <=_c t
              ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [15]
          proof
            let k be A->bool;
            k = {}
            ==> k SUBSET s /\ k <=_c t
            ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [16]
            proof
              assume k = {} [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_EMPTY_LE]),4,6,14,17;
            ~(k = {})
            ==> k SUBSET s /\ k <=_c t
            ==> k = {} \/ k SUBSET s /\ ~(k = {}) /\ k <=_c t [18]
            proof
              assume ~(k = {}) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_EMPTY_LE]),4,6,14,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:A->bool = {}")),4,6,14,16,18;
          !x.
              x SUBSET s /\ x <=_c t
              ==> x = {} \/ x SUBSET s /\ ~(x = {}) /\ x <=_c t [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "k:A->bool")),4,6,14,15;
          !x.
              x IN {k | k SUBSET s /\ k <=_c t}
              ==> x IN
                  {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_UNION; IN_SING]),4,6,14,20;
          {k | k SUBSET s /\ k <=_c t} SUBSET
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [SUBSET]),4,6,14,21;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,14,22;
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
          ==> {({} :A->bool)} <=_c
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [24]
          proof
            assume INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [25];
            FINITE {({} :A->bool)} /\
            INFINITE
            {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [FINITE_SING]),4,6,14,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_FINITE_INFINITE),4,6,14,25,26;
          !x. x IN s ==> {x} SUBSET s /\ ~({x} = {}) /\ {x} <=_c t [27]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SING_SUBSET; NOT_INSERT_EMPTY; CARD_SING_LE]),6,14;
          (!x.
               x IN s
               ==> (\x. {x}) x IN
                   {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}) /\
          (!x y.
               x IN s /\ y IN s /\ (\x. {x}) x = (\x. {x}) y ==> x = y) [28]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SET_RULE (parse_term "{a} = {b} <=> a = b"); IN_ELIM_THM])),6,14,27;
          ?f.
              (!x.
                   x IN s
                   ==> f x IN {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}) /\
              (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x:A. {x}")),6,14,28;
          s <=_c {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [30]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [le_c]),6,14,29;
          INFINITE s
          ==> INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_INFINITE)),6,14,30;
          INFINITE {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "INFINITE(s:A->bool)")),4,6,14,31;
          (INFINITE
           {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
           ==> {({} :A->bool)} <=_c
               {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}) /\
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,24,32;
          INFINITE {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} /\
          {({} :A->bool)} <=_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),4,6,14,33;
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} =_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_ADD_ABSORB_LEFT),4,6,14,34;
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),4,6,14,35;
          {({} :A->bool)} UNION
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
          {({} :A->bool)} +_c
          {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t}
          ==> {({} :A->bool)} UNION
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} <=_c
              {k | k SUBSET s /\ ~(k = ({} :A->bool)) /\ k <=_c t} [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)),4,6,14,36;
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand UNION_LE_ADD_C)) lhand) snd)),4,6,14,37;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} /\
          {{}} UNION {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,23,38;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term
     "{{}} UNION\n      {k:A->bool | k SUBSET s /\\ ~(k = {}) /\\ k <=_c (t:B->bool)}")),4,6,14,39;
          !k.
              k SUBSET s
              ==> ~(k = {})
              ==> (?f. IMAGE f t = k)
              ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [41]
          proof
            let k be A->bool;
            k SUBSET s
            ==> ~(k = {})
            ==> (?f. IMAGE f t = k)
            ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [42]
            proof
              assume k SUBSET s [43];
              ~(k = {})
              ==> (?f. IMAGE f t = k)
              ==> (?y. y IN s ^_c t /\ (\f. IMAGE f t) y = k) [44]
              proof
                assume ~(k = {}) [45];
                !f.
                    ~(IMAGE f t = {})
                    ==> IMAGE f t SUBSET s
                    ==> (?y.
                             y IN s ^_c t /\
                             (\f. IMAGE f t) y = IMAGE f t) [46]
                proof
                  let f be B->A;
                  assume ~(IMAGE f t = {}) [47];
                  assume IMAGE f t SUBSET s [48];
                  (!x. x IN t ==> f x IN s) /\
                  IMAGE (\y. if y IN t then f y else @y. F) t =
                  IMAGE f t [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,14,48,47;
                  (\y. if y IN t then f y else @y. F) IN s ^_c t /\
                  (\f. IMAGE f t) (\y. if y IN t then f y else @y. F) =
                  IMAGE f t [50]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [exp_c; IN_ELIM_THM])),4,6,14,48,47,49;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\y. if y IN t then (f:B->A) y else @y. F"))),4,6,14,48,47,50;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:B->A") ((o) SUBST_ALL_TAC SYM)))),4,6,14,43,45,46;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC)),4,6,14,43,44;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC)),4,6,14,42;
          ?g.
              !k.
                  k SUBSET s
                  ==> ~(k = {})
                  ==> (?f. IMAGE f t = k)
                  ==> (?y. y IN s ^_c t /\ g y = k) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\f:B->A. IMAGE f t")),4,6,14,41;
          ?g.
              !x.
                  x IN {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t}
                  ==> (?y. y IN s ^_c t /\ g y = x) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FORALL_IN_GSPEC; IMP_CONJ; LE_C_IMAGE]),4,6,14,51;
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c s ^_c t [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [LE_C]),4,6,14,52;
          {k | k SUBSET s /\ k <=_c t} <=_c
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} /\
          {k | k SUBSET s /\ ~(k = {}) /\ k <=_c t} <=_c s ^_c t [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,14,40,53;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "{k:A->bool | k SUBSET s /\\ ~(k = {}) /\\ k <=_c (t:B->bool)}")),4,6,14,54;
        {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t [55]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t:B->bool = {}")),4,6,9,13;
        !R.
            (!x y. R (x,y) ==> x IN t /\ y IN s) /\
            (!x. x IN t ==> (?!y. R (x,y)))
            ==> (!x.
                     x IN R
                     ==> (?x' y. (x' IN t /\ y IN s) /\ x = x',y)) /\
                R =_c t [56]
        proof
          let R be B#A->bool;
          !p1 p2.
              p1,p2 IN R
              ==> (!x. x IN t ==> (?!y. R (x,y)))
              ==> (!x y. R (x,y) ==> x IN t /\ y IN s)
              ==> (?x y. (x IN t /\ y IN s) /\ p1,p2 = x,y) [57]
          proof
            let p1 be B;
            let p2 be A;
            assume p1,p2 IN R [58];
            assume !x. x IN t ==> (?!y. R (x,y)) [59];
            assume !x y. R (x,y) ==> x IN t /\ y IN s [60];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),4,6,60,59,58;
          (!x. x IN t ==> (?!y. R (x,y)))
          ==> (!x y. R (x,y) ==> x IN t /\ y IN s)
          ==> R =_c t [61]
          proof
            assume !x. x IN t ==> (?!y. R (x,y)) [62];
            assume !x y. R (x,y) ==> x IN t /\ y IN s [63];
            (!p1 p2. p1,p2 IN R ==> p1 IN t) /\
            (!y.
                 y IN t
                 ==> (?p1 p2. p1,p2 IN R /\ p1 = y) /\
                     (!p1 p2 p1' p2'.
                          (p1,p2 IN R /\ p1 = y) /\
                          p1',p2' IN R /\
                          p1' = y
                          ==> p1,p2 = p1',p2')) [64]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PAIR_EQ; IN]),4,6,63,62;
            (!x. x IN R ==> FST x IN t) /\
            (!y. y IN t ==> (?!x. x IN R /\ FST x = y)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_DEF; FORALL_PAIR_THM; EXISTS_PAIR_THM]),4,6,63,62,64;
            ?f.
                (!x. x IN R ==> f x IN t) /\
                (!y. y IN t ==> (?!x. x IN R /\ f x = y)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "FST:B#A->B")),4,6,63,62,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [eq_c]),4,6,63,62,66;
          (!x y. R (x,y) ==> x IN t /\ y IN s) /\
          (!x. x IN t ==> (?!y. R (x,y)))
          ==> (!p1 p2.
                   p1,p2 IN R
                   ==> (?x y. (x IN t /\ y IN s) /\ p1,p2 = x,y)) /\
              R =_c t [67]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,6,57,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,6,67;
        !x.
            (!x' y. x (x',y) ==> x' IN t /\ y IN s) /\
            (!x'. x' IN t ==> (?!y. x (x',y)))
            ==> (!x'.
                     x' IN x ==> (?x y. (x IN t /\ y IN s) /\ x' = x,y)) /\
                x =_c t [68]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "R:B#A->bool")),4,6,56;
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))} SUBSET
        {k | k SUBSET t *_c s /\ k =_c t} [69]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; mul_c; IN_ELIM_THM]),4,6,68;
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))} <=_c
        {k | k SUBSET t *_c s /\ k =_c t} [70]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,6,69;
        s ^_c t <=_c
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))}
        ==> s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [71]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)),4,6,70;
        s ^_c t =_c
        {R | (!x y. R (x,y) ==> x IN t /\ y IN s) /\
             (!x. x IN t ==> (?!y. R (x,y)))}
        ==> s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [72]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE))),4,6,71;
        s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} [73] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "s:A->bool"; parse_term "t:B->bool"]
     CARD_EXP_GRAPH_PAIRED)),4,6,72;
        t *_c s <=_c s [74]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [CARD_MUL_ABSORB_LE]),4,6;
        !p.
            (!x y. x IN t *_c s /\ y IN t *_c s /\ p x = p y ==> x = y)
            ==> (!x. x IN t *_c s ==> p x IN s)
            ==> (?f.
                     (!x.
                          x IN {k | k SUBSET t *_c s /\ k =_c t}
                          ==> f x IN {k | k SUBSET s /\ k =_c t}) /\
                     (!x y.
                          x IN {k | k SUBSET t *_c s /\ k =_c t} /\
                          y IN {k | k SUBSET t *_c s /\ k =_c t} /\
                          f x = f y
                          ==> x = y)) [75]
        proof
          let p be B#A->A;
          assume !x y.
                     x IN t *_c s /\ y IN t *_c s /\ p x = p y
                     ==> x = y [76];
          assume !x. x IN t *_c s ==> p x IN s [77];
          !u.
              u SUBSET t *_c s /\ u =_c t
              ==> IMAGE p u SUBSET s /\ IMAGE p u =_c t [78]
          proof
            let u be B#A->bool;
            u =_c t ==> u SUBSET t *_c s ==> IMAGE p u SUBSET s [79]
            proof
              assume u =_c t [80];
              assume u SUBSET t *_c s [81];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76,81,80;
            u =_c t ==> u SUBSET t *_c s ==> IMAGE p u =_c t [82]
            proof
              assume u =_c t [83];
              assume u SUBSET t *_c s [84];
              !x y. x IN u /\ y IN u /\ p x = p y ==> x = y [85]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76,84,83;
              IMAGE p u =_c u [86]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMAGE),4,6,77,76,84,83,85;
              IMAGE p u =_c u /\ u =_c t [87]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,6,77,76,84,83,86;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "u:B#A->bool")),4,6,77,76,84,83,87;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,77,76,79,82;
          !x.
              x SUBSET t *_c s /\ x =_c t
              ==> IMAGE p x SUBSET s /\ IMAGE p x =_c t [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:B#A->bool")),4,6,77,76,78;
          !x y.
              (x SUBSET t *_c s /\ x =_c t) /\
              (y SUBSET t *_c s /\ y =_c t) /\
              IMAGE p x = IMAGE p y
              ==> x = y [89]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,6,77,76;
          (!x.
               x SUBSET t *_c s /\ x =_c t
               ==> IMAGE p x SUBSET s /\ IMAGE p x =_c t) /\
          (!x y.
               (x SUBSET t *_c s /\ x =_c t) /\
               (y SUBSET t *_c s /\ y =_c t) /\
               IMAGE p x = IMAGE p y
               ==> x = y) [90]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,6,77,76,88,89;
          (!x.
               x IN {k | k SUBSET t *_c s /\ k =_c t}
               ==> IMAGE p x IN {k | k SUBSET s /\ k =_c t}) /\
          (!x y.
               x IN {k | k SUBSET t *_c s /\ k =_c t} /\
               y IN {k | k SUBSET t *_c s /\ k =_c t} /\
               IMAGE p x = IMAGE p y
               ==> x = y) [91]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,6,77,76,90;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (p:B#A->A)")),4,6,77,76,91;
        (?f.
             (!x. x IN t *_c s ==> f x IN s) /\
             (!x y.
                  x IN t *_c s /\ y IN t *_c s /\ f x = f y ==> x = y))
        ==> (?f.
                 (!x.
                      x IN {k | k SUBSET t *_c s /\ k =_c t}
                      ==> f x IN {k | k SUBSET s /\ k =_c t}) /\
                 (!x y.
                      x IN {k | k SUBSET t *_c s /\ k =_c t} /\
                      y IN {k | k SUBSET t *_c s /\ k =_c t} /\
                      f x = f y
                      ==> x = y)) [92]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:B#A->A") STRIP_ASSUME_TAC)),4,6,75;
        t *_c s <=_c s
        ==> {k | k SUBSET t *_c s /\ k =_c t} <=_c
            {k | k SUBSET s /\ k =_c t} [93]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [le_c]),4,6,92;
        {k | k SUBSET t *_c s /\ k =_c t} <=_c
        {k | k SUBSET s /\ k =_c t} [94]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(t:B->bool) *_c (s:A->bool) <=_c s") MP_TAC),4,6,74,93;
        s ^_c t <=_c {k | k SUBSET t *_c s /\ k =_c t} /\
        {k | k SUBSET t *_c s /\ k =_c t} <=_c
        {k | k SUBSET s /\ k =_c t} [95]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,73,94;
        s ^_c t <=_c {k | k SUBSET s /\ k =_c t} [96]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "{k | k SUBSET ((t:B->bool) *_c (s:A->bool)) /\\ k =_c t}")),4,6,95;
        {k | k SUBSET s /\ k =_c t} <=_c {k | k SUBSET s /\ k <=_c t} /\
        {k | k SUBSET s /\ k <=_c t} <=_c s ^_c t /\
        s ^_c t <=_c {k | k SUBSET s /\ k =_c t} [97]
          by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC),4,6,8,55,96;
        {k | k SUBSET s /\ k =_c t} =_c s ^_c t /\
        {k | k SUBSET s /\ k <=_c t} =_c s ^_c t [98]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!s:A->bool t:B->bool u:C->bool.\\n          s <=_c t /\\\\ t <=_c u /\\\\ u <=_c s\\n          ==> s =_c u /\\\\ t =_c u\"),\n      (then_\n         (thenl_ (then_ (SIMP_TAC [GSYM CARD_LE_ANTISYM]) (REPEAT STRIP_TAC))\n            [TRANS_TAC CARD_LE_TRANS (parse_term \"t:B->bool\");\n            TRANS_TAC CARD_LE_TRANS (parse_term \"s:A->bool\")])\n         (ASM_SIMP_TAC []))) in\nMATCH_MP_TAC lemma"),4,6,97;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,98;
      ~(t <=_c s)
      ==> {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) /\
          (if F
           then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
           else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [99]
      proof
        assume ~(t <=_c s) [100];
        !k. ~(k SUBSET s /\ k =_c t) [101]
        proof
          let k be A->bool;
          k =_c t ==> k SUBSET s ==> t <=_c s [102]
          proof
            assume k =_c t [103];
            assume k SUBSET s [104];
            t =_c k [105]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,104,103,103;
            t <=_c k [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),4,104,103,105;
            t <=_c k /\ k <=_c s [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),4,104,103,106;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "k:A->bool")),4,104,103,107;
          k SUBSET s /\ k =_c t ==> t <=_c s [108]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,102;
          ~(t <=_c s) ==> ~(k SUBSET s /\ k =_c t) [109]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONTRAPOS_THM]),4,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),4,100,109;
        !x. ~(x SUBSET s /\ x =_c t) [110]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "k:A->bool")),4,100,101;
        {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) [111]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM]),4,100,110;
        !k. k SUBSET s ==> k <=_c t [112]
        proof
          let k be A->bool;
          k SUBSET s ==> k <=_c t [113]
          proof
            assume k SUBSET s [114];
            s <=_c t [115]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CARD_LE_TOTAL]),4,100,114;
            k <=_c s /\ s <=_c t [116]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),4,100,114,115;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "s:A->bool")),4,100,114,116;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,100,113;
        {k | k SUBSET s /\ k <=_c t} = {k | k SUBSET s} [117]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | P x} <=> !x. P x ==> Q x")]),4,100,112;
        {k | k SUBSET s /\ k <=_c t} =_c {k | k SUBSET s} [118]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_EQ_REFL_IMP),4,100,117;
        {k | k SUBSET s /\ k <=_c t} =_c {k | k SUBSET s} /\
        {k | k SUBSET s} =_c (:bool) ^_c s [119]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EXP_POWERSET]),4,100,118;
        {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s [120]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "{k:A->bool | k SUBSET s}")),4,100,119;
        {k | k SUBSET s /\ k =_c t} =_c ({} :(B->A)->bool) /\
        {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s [121]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,100,111,120;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,100,121;
      {k | k SUBSET s /\ k =_c t} =_c
      (if t <=_c s then s ^_c t else {}) /\
      (if t <=_c s
       then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
       else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s) [122]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,99;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,122;
    ~INFINITE s
    ==> (INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
    ==> (if t <=_c s
     then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
     else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)) [123]
    proof
      assume ~INFINITE s [124];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),124;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "INFINITE(s:A->bool)")),3,123;
  (!(s :A->bool).
   (!(t :B->bool).
    (INFINITE s
     ==> {k | k SUBSET s /\ k =_c t} =_c
         (if t <=_c s then s ^_c t else {})) /\
    (INFINITE s
     ==> (if t <=_c s
          then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
          else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s)))) [125]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(s :A->bool).
   (!(t :B->bool).
    INFINITE s
    ==> {k | k SUBSET s /\ k =_c t} =_c
        (if t <=_c s then s ^_c t else {}))) /\
  (!(s :A->bool).
   (!(t :B->bool).
    INFINITE s
    ==> (if t <=_c s
         then {k | k SUBSET s /\ k <=_c t} =_c s ^_c t
         else {k | k SUBSET s /\ k <=_c t} =_c (:bool) ^_c s))) [126]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),125;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!s:A->bool t:B->bool.\n        INFINITE s\n        ==> { k | k SUBSET s /\\ k =_c t} =_c\n            (if t <=_c s then s ^_c t else {})) /\\\n   (!s:A->bool t:B->bool.\n        INFINITE s\n        ==> if t <=_c s then { k | k SUBSET s /\\ k <=_c t} =_c s ^_c t\n            else { k | k SUBSET s /\\ k <=_c t} =_c (:bool) ^_c s)") (ACCEPT_TAC o CONJUNCT2)),126;
|miz}));;

let CARD_EQ_FULLSIZE_POWERSET = Miz3_inline.prove
 (`!s:A->bool.
        INFINITE s ==> {t | t SUBSET s /\ t =_c s} =_c {t | t SUBSET s}`,
  ("@binding:Library/card.ml:2930:4:CARD_EQ_FULLSIZE_POWERSET:0", {miz|!(s:A->bool). (INFINITE s ==> {t | t SUBSET s /\ t =_c s} =_c {t | t SUBSET s})
proof
  let s be A->bool;
  assume INFINITE s [hyp];
  FINITE (:bool) /\ INFINITE s [sufficient8] by ASM_REWRITE_TAC [FINITE_BOOL], hyp;
  (:bool) <=_c s [sufficient7] by MATCH_MP_TAC CARD_LE_FINITE_INFINITE, sufficient8;
  INFINITE s /\ (:bool) <=_c s /\ s <=_c (:bool) ^_c s [sufficient6] by ASM_SIMP_TAC [CARD_LT_IMP_LE; CARD_EXP_CANTOR], hyp, sufficient7;
  s ^_c s =_c (:bool) ^_c s [sufficient5] by MATCH_MP_TAC CARD_EXP_ABSORB, sufficient6;
  s ^_c s =_c (:bool) ^_c s /\ (:bool) ^_c s =_c {t | t SUBSET s} [sufficient4] by ASM_REWRITE_TAC [CARD_EXP_POWERSET], hyp, sufficient5;
  s ^_c s =_c {t | t SUBSET s} [sufficient3] by TRANS_TAC CARD_EQ_TRANS `(:bool) ^_c (s:A->bool)`, hyp, sufficient4;
  {k | k SUBSET s /\ k =_c s} =_c s ^_c s
  ==> {t | t SUBSET s /\ t =_c s} =_c {t | t SUBSET s} [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS), sufficient3;
  {k | k SUBSET s /\ k =_c s} =_c (if s <=_c s then s ^_c s else {})
  ==> {t | t SUBSET s /\ t =_c s} =_c {t | t SUBSET s} [sufficient] by REWRITE_TAC [CARD_LE_REFL], sufficient2;
qed by FIRST_ASSUM
  ((o) ((o) MP_TAC (ISPEC `s:A->bool`))
     (MATCH_MP CARD_EQ_RESTRICTED_POWERSET)), hyp, sufficient;
|miz}));;

let CARD_EQ_EXP_INFINITE_FINITE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
       INFINITE s /\ FINITE t /\ ~(t = {}) ==> s ^_c t =_c s`,
  ("@binding:Library/card.ml:2945:4:CARD_EQ_EXP_INFINITE_FINITE:0", {miz|(!(s :A->bool).
 (!(t :B->bool). INFINITE s /\ FINITE t /\ ~(t = {}) ==> s ^_c t =_c s)) [1]
proof
  (!(s :A->bool).
   INFINITE s
   ==> (!(t :B->bool). FINITE t ==> ~(t = {}) ==> s ^_c t =_c s)) [2]
  proof
    let s be A->bool;
    INFINITE s ==> (!(t :B->bool). FINITE t ==> ~(t = {}) ==> s ^_c t =_c s) [3]
    proof
      assume INFINITE s [4];
      !b (t :B->bool).
          (~((t :B->bool) = {}) ==> s ^_c (t :B->bool) =_c s) /\
          ~(b IN (t :B->bool)) /\
          FINITE (t :B->bool)
          ==> s ^_c (b INSERT (t :B->bool)) =_c s [5]
      proof
        let b be B;
        let t be B->bool;
        t = {}
        ==> (~(t = {}) ==> s ^_c t =_c s) /\ ~(b IN t) /\ FINITE t
        ==> s ^_c (b INSERT t) =_c s [6]
        proof
          assume t = {} [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [CARD_EXP_SING]),4,7;
        ~(t = {})
        ==> (~(t = {}) ==> s ^_c t =_c s) /\ ~(b IN t) /\ FINITE t
        ==> s ^_c (b INSERT t) =_c s [8]
        proof
          assume ~(t = {}) [9];
          FINITE t
          ==> ~(b IN t)
          ==> s ^_c t =_c s
          ==> s ^_c (b INSERT t) =_c s [10]
          proof
            assume FINITE t [11];
            assume ~(b IN t) [12];
            assume s ^_c t =_c s [13];
            s ^_c {b} *_c s ^_c t =_c s *_c s [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_MUL_CONG; CARD_EQ_REFL; CARD_EXP_SING]),4,9,13,12,11;
            s ^_c ({b} +_c t) =_c s ^_c {b} *_c s ^_c t
            ==> s ^_c ({b} +_c t) =_c s *_c s [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS)),4,9,13,12,11,14;
            s ^_c ({b} +_c t) =_c s *_c s [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand CARD_EXP_ADD)) lhand) snd)),4,9,13,12,11,15;
            s ^_c ({b} UNION t) =_c s ^_c ({b} +_c t) /\
            s ^_c ({b} +_c t) =_c s *_c s [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CARD_EXP_CONG;
  CARD_EQ_REFL;
  CARD_DISJOINT_UNION;
  GSYM DISJOINT;
  DISJOINT_SING]),4,9,13,12,11,16;
            s ^_c ({b} UNION t) =_c s *_c s [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS
  (parse_term "(s:A->bool) ^_c ({b:B} +_c (t:B->bool))")),4,9,13,12,11,17;
            s ^_c (b INSERT t) =_c s *_c s [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "a INSERT s = {a} UNION s")]),4,9,13,12,11,18;
            s ^_c (b INSERT t) =_c s *_c s /\ s *_c s =_c s [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_SQUARE_INFINITE]),4,9,13,12,11,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(s:A->bool) *_c s")),4,9,13,12,11,20;
          s ^_c t =_c s /\ ~(b IN t) /\ FINITE t
          ==> s ^_c (b INSERT t) =_c s [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CARD_EXP_SING]),4,9,21;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "t:B->bool = {}")),4,6,8;
      !x (t :B->bool).
          (~((t :B->bool) = {}) ==> s ^_c (t :B->bool) =_c s) /\
          ~(x IN (t :B->bool)) /\
          FINITE (t :B->bool)
          ==> s ^_c (x INSERT (t :B->bool)) =_c s [22]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "b:B"; parse_term "t:B->bool"]),4,5;
      (~(({} :B->bool) = ({} :B->bool)) ==> s ^_c ({} :B->bool) =_c s) /\
      (!x t.
           (~(t = ({} :B->bool)) ==> s ^_c t =_c s) /\
           ~(x IN t) /\
           FINITE t
           ==> ~(x INSERT t = ({} :B->bool))
           ==> s ^_c (x INSERT t) =_c s) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_INSERT_EMPTY]),4,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,23;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More about cardinality of lists and restricted powersets etc.             *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_FINITE_SUBSETS = Miz3_inline.prove
 (`!s:A->bool. INFINITE(s) ==> {t | t SUBSET s /\ FINITE t} =_c s`,
  ("@binding:Library/card.ml:2967:4:CARD_EQ_FINITE_SUBSETS:0", {miz|!(s:A->bool). (INFINITE s ==> {t | t SUBSET s /\ FINITE t} =_c s)
proof
  let s be A->bool;
  assume INFINITE s [hyp];
  {t | t SUBSET s /\ FINITE t} <=_c s /\
  s <=_c {t | t SUBSET s /\ FINITE t} [sufficient]
  proof
    thus {t | t SUBSET s /\ FINITE t} <=_c s
    proof
      {t | t SUBSET s /\ FINITE t} <=_c {l | forall x. MEM x l ==> x IN s} /\
      {l | forall x. MEM x l ==> x IN s} <=_c s [sufficient3]
      proof
        thus {t | t SUBSET s /\ FINITE t} <=_c {l | forall x. MEM x l ==> x IN s}
        proof
          exists g.
              forall x.
                  x SUBSET s /\ FINITE x
                  ==> (exists y. (forall x. MEM x y ==> x IN s) /\ g y = x) [sufficient5]
          proof
            take (set_of_list :(A)list->A->bool);
            now [sufficient6]
              let t be A->bool;
              thus t SUBSET s /\ FINITE t
              ==> (exists y. (forall x. MEM x y ==> x IN s) /\ set_of_list y = t)
              proof
                assume t SUBSET s /\ FINITE t [hyp2];
                take list_of_set t;
              qed by ASM_SIMP_TAC [MEM_LIST_OF_SET; GSYM SUBSET; SET_OF_LIST_OF_SET], hyp2;
            end;
          qed by X_GEN_TAC `t:A->bool`, hyp, sufficient6;
        qed by REWRITE_TAC [LE_C; IN_ELIM_THM], sufficient5;
        thus {l | forall x. MEM x l ==> x IN s} <=_c s
        proof
          {l | forall x. MEM x l ==> x IN s} =_c s [sufficient4] by MATCH_MP_TAC CARD_EQ_LIST_GEN, hyp;
        qed by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient4;
      end;
    qed by TRANS_TAC CARD_LE_TRANS `{l:A list | !x. MEM x l ==> x IN s}`, hyp, sufficient3;
    thus s <=_c {t | t SUBSET s /\ FINITE t}
    proof
      exists f.
          (forall x. x IN s ==> f x IN {t | t SUBSET s /\ FINITE t}) /\
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient2]
      proof
        take (\(x :A). {x});
      qed by (REWRITE_TAC [IN_ELIM_THM; FINITE_SING] THEN SET_TAC []), hyp;
    qed by REWRITE_TAC [le_c], sufficient2;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_LE_LIST = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s <=_c t
        ==> {l | !x. MEM x l ==> x IN s} <=_c {l | !x. MEM x l ==> x IN t}`,
  ("@binding:Library/card.ml:2983:4:CARD_LE_LIST:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t
==> {l | forall x. MEM x l ==> x IN s} <=_c
    {l | forall x. MEM x l ==> x IN t})
proof
  let s be A->bool;
  let t be B->bool;
  now [sufficient2]
    let f be A->B;
    assume forall x. x IN s ==> f x IN t [hyp];
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp2];
    thus exists f.
        (forall x.
             (forall x'. MEM x' x ==> x' IN s)
             ==> (forall x'. MEM x' (f x) ==> x' IN t)) /\
        (forall x y.
             (forall x'. MEM x' x ==> x' IN s) /\
             (forall x. MEM x y ==> x IN s) /\
             f x = f y
             ==> x = y)
    proof
      (forall x.
           (forall x'. MEM x' x ==> x' IN s)
           ==> (forall x'. MEM x' (MAP f x) ==> x' IN t)) /\
      ((forall x.
            (forall x'. MEM x' x ==> x' IN s)
            ==> (forall x'. MEM x' (MAP f x) ==> x' IN t))
       ==> (forall x y.
                (forall x'. MEM x' x ==> x' IN s) /\
                (forall x. MEM x y ==> x IN s) /\
                MAP f x = MAP f y
                ==> x = y)) [sufficient4]
      proof
        thus forall x.
            (forall x'. MEM x' x ==> x' IN s)
            ==> (forall x'. MEM x' (MAP f x) ==> x' IN t) by (REWRITE_TAC [MEM_MAP] THEN ASM_MESON_TAC []), hyp, hyp2;
        thus (forall x.
             (forall x'. MEM x' x ==> x' IN s)
             ==> (forall x'. MEM x' (MAP f x) ==> x' IN t))
        ==> (forall x y.
                 (forall x'. MEM x' x ==> x' IN s) /\
                 (forall x. MEM x y ==> x IN s) /\
                 MAP f x = MAP f y
                 ==> x = y)
        proof
          assume forall x.
              (forall x'. MEM x' x ==> x' IN s)
              ==> (forall x'. MEM x' (MAP f x) ==> x' IN t) [hyp3];
          (forall x.
              (forall x'. MEM x' x ==> x' IN s) /\
              (forall x. MEM x [] ==> x IN s) /\
              MAP f x = MAP f []
              ==> x = []) [base] by SIMP_TAC [MAP_EQ_NIL; MAP];
          now [step]
            let h be A;
            let t' be (A)list;
            assume forall x.
                (forall x'. MEM x' x ==> x' IN s) /\
                (forall x. MEM x t' ==> x IN s) /\
                MAP f x = MAP f t'
                ==> x = t' [hyp4];
            thus forall x.
                (forall x'. MEM x' x ==> x' IN s) /\
                (forall x. MEM x (CONS h t') ==> x IN s) /\
                MAP f x = MAP f (CONS h t')
                ==> x = CONS h t'
            proof
              (forall x. MEM x [] ==> x IN s) /\
              (forall x. MEM x (CONS h t') ==> x IN s) /\
              MAP f [] = CONS (f h) (MAP f t')
              ==> [] = CONS h t' [base2] by REWRITE_TAC [MAP; NOT_CONS_NIL; MEM; CONS_11];
              now [step2]
                let h' be A;
                let t'' be (A)list;
                assume (forall x. MEM x t'' ==> x IN s) /\
                (forall x. MEM x (CONS h t') ==> x IN s) /\
                MAP f t'' = CONS (f h) (MAP f t')
                ==> t'' = CONS h t' [hyp5];
                thus (forall x. MEM x (CONS h' t'') ==> x IN s) /\
                (forall x. MEM x (CONS h t') ==> x IN s) /\
                MAP f (CONS h' t'') = CONS (f h) (MAP f t')
                ==> CONS h' t'' = CONS h t' by (REWRITE_TAC [MAP; NOT_CONS_NIL; MEM; CONS_11] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
              end;
              forall x.
                  (forall x'. MEM x' x ==> x' IN s) /\
                  (forall x. MEM x (CONS h t') ==> x IN s) /\
                  MAP f x = CONS (f h) (MAP f t')
                  ==> x = CONS h t' [sufficient6] by LIST_INDUCT_TAC, base2, step2;
            qed by SIMP_TAC [MAP_EQ_NIL; MAP], hyp, hyp2, hyp3, hyp4, sufficient6;
          end;
          forall y x.
              (forall x'. MEM x' x ==> x' IN s) /\
              (forall x. MEM x y ==> x IN s) /\
              MAP f x = MAP f y
              ==> x = y [sufficient5] by LIST_INDUCT_TAC, base, step;
        qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient5;
      end;
      (forall x.
           (forall x'. MEM x' x ==> x' IN s)
           ==> (forall x'. MEM x' (MAP f x) ==> x' IN t)) /\
      (forall x y.
           (forall x'. MEM x' x ==> x' IN s) /\
           (forall x. MEM x y ==> x IN s) /\
           MAP f x = MAP f y
           ==> x = y) [sufficient3] by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient4;
    qed by EXISTS_TAC `MAP (f:A->B)`, hyp, hyp2, sufficient3;
  end;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
  ==> (exists f.
           (forall x.
                (forall x'. MEM x' x ==> x' IN s)
                ==> (forall x'. MEM x' (f x) ==> x' IN t)) /\
           (forall x y.
                (forall x'. MEM x' x ==> x' IN s) /\
                (forall x. MEM x y ==> x IN s) /\
                f x = f y
                ==> x = y)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [le_c; IN_ELIM_THM], sufficient;
|miz}));;

let CARD_LE_SUBPOWERSET = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s <=_c t /\ (!f s. P s ==> Q(IMAGE f s))
        ==> {u | u SUBSET s /\ P u} <=_c {v | v SUBSET t /\ Q v}`,
  ("@binding:Library/card.ml:2997:4:CARD_LE_SUBPOWERSET:0", {miz|parameter P be (A->bool)->bool;
parameter Q be (B->bool)->bool;
forall s t.
    s <=_c t /\ (forall f s. P s ==> Q (IMAGE f s))
    ==> {u | u SUBSET s /\ P u} <=_c {v' | v' SUBSET t /\ Q v'}
proof
  let s be A->bool;
  let t be B->bool;
  now [sufficient2]
    let f be A->B;
    assume forall x. x IN s ==> f x IN t [hyp];
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp2];
    assume forall f s. P s ==> Q (IMAGE f s) [hyp3];
    thus exists f.
        (forall x. x SUBSET s /\ P x ==> f x SUBSET t /\ Q (f x)) /\
        (forall x y.
             (x SUBSET s /\ P x) /\ (y SUBSET s /\ P y) /\ f x = f y
             ==> x = y)
    proof
      (forall x. x SUBSET s /\ P x ==> IMAGE f x SUBSET t /\ Q (IMAGE f x)) /\
      (forall x y.
           (x SUBSET s /\ P x) /\
           (y SUBSET s /\ P y) /\
           IMAGE f x = IMAGE f y
           ==> x = y) [sufficient3] by (ASM_SIMP_TAC [] THEN ASM SET_TAC []), hyp, hyp2, hyp3;
    qed by EXISTS_TAC `IMAGE (f:A->B)`, hyp, hyp2, hyp3, sufficient3;
  end;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
  (forall f s. P s ==> Q (IMAGE f s))
  ==> (exists f.
           (forall x. x SUBSET s /\ P x ==> f x SUBSET t /\ Q (f x)) /\
           (forall x y.
                (x SUBSET s /\ P x) /\ (y SUBSET s /\ P y) /\ f x = f y
                ==> x = y)) [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC)
       ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [le_c; IN_ELIM_THM], sufficient;
|miz}));;

let CARD_LE_FINITE_SUBSETS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
    s <=_c t
    ==> {u | u SUBSET s /\ FINITE u} <=_c {v | v SUBSET t /\ FINITE v}`,
  ("@binding:Library/card.ml:3005:4:CARD_LE_FINITE_SUBSETS:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t
==> {u | u SUBSET s /\ FINITE u} <=_c {v' | v' SUBSET t /\ FINITE v'})
proof
  let s be A->bool;
  let t be B->bool;
  assume s <=_c t [hyp];
  s <=_c t /\ (!(f :A->B). forall s. FINITE s ==> FINITE (IMAGE f s)) [sufficient] by ASM_SIMP_TAC [FINITE_IMAGE], hyp;
qed by MATCH_MP_TAC CARD_LE_SUBPOWERSET, sufficient;
|miz}));;

let CARD_LE_COUNTABLE_SUBSETS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
    s <=_c t
    ==> {u | u SUBSET s /\ COUNTABLE u} <=_c {v | v SUBSET t /\ COUNTABLE v}`,
  ("@binding:Library/card.ml:3012:4:CARD_LE_COUNTABLE_SUBSETS:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t
==> {u | u SUBSET s /\ COUNTABLE u} <=_c
    {v' | v' SUBSET t /\ COUNTABLE v'})
proof
  let s be A->bool;
  let t be B->bool;
  assume s <=_c t [hyp];
  s <=_c t /\
  (!(f :A->B). forall s. COUNTABLE s ==> COUNTABLE (IMAGE f s)) [sufficient] by ASM_SIMP_TAC [COUNTABLE_IMAGE], hyp;
qed by MATCH_MP_TAC CARD_LE_SUBPOWERSET, sufficient;
|miz}));;

let CARD_LE_POWERSET = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
    s <=_c t ==> {u | u SUBSET s} <=_c {v | v SUBSET t}`,
  ("@binding:Library/card.ml:3019:4:CARD_LE_POWERSET:0", {miz|!(s:A->bool) (t:B->bool). (s <=_c t ==> {u | u SUBSET s} <=_c {v' | v' SUBSET t})
proof
  let s be A->bool;
  let t be B->bool;
  assume s <=_c t [hyp];
  (s :A->bool) <=_c t /\ (!(f :A->B). (!(s :A->bool). true ==> true)) [sufficient2] by ASM_SIMP_TAC [], hyp;
  {u | u SUBSET s /\ true} <=_c {v' | v' SUBSET t /\ true} [sufficient] by MATCH_MP_TAC CARD_LE_SUBPOWERSET, sufficient2;
qed by PURE_ONCE_REWRITE_TAC
  [SET_RULE `{x | x SUBSET y} = {x | x SUBSET y /\ T}`], sufficient;
|miz}));;

let CARD_POWERSET_CONG = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        s =_c t ==> {u | u SUBSET s} =_c {v | v SUBSET t}`,
  ("@binding:Library/card.ml:3027:4:CARD_POWERSET_CONG:0", {miz|!(s:A->bool) (t:B->bool). (s =_c t ==> {u | u SUBSET s} =_c {v' | v' SUBSET t}) by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_POWERSET];
|miz}));;

let COUNTABLE_LIST_GEN = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE s ==> COUNTABLE {l | !x. MEM x l ==> x IN s}`,
  ("@binding:Library/card.ml:3032:4:COUNTABLE_LIST_GEN:0", {miz|!(s:A->bool). (COUNTABLE s ==> COUNTABLE {l | forall x. MEM x l ==> x IN s})
proof
  let s be A->bool;
  {l | forall x. MEM x l ==> x IN (:num)} =_c (:num) [sufficient4] by (REWRITE_TAC [IN_UNIV; SET_RULE `{x | T} = UNIV`] THEN SIMP_TAC [CARD_EQ_LIST; num_INFINITE]);
  {l | forall x. MEM x l ==> x IN (:num)} <=_c (:num) [sufficient3] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient4;
  {l | forall x. MEM x l ==> x IN s} <=_c
  {l | forall x. MEM x l ==> x IN (:num)}
  ==> {l | forall x. MEM x l ==> x IN s} <=_c (:num) [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient3;
  s <=_c (:num) ==> {l | forall x. MEM x l ==> x IN s} <=_c (:num) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_LIST)), sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let COUNTABLE_LIST = Miz3_inline.prove
 (`COUNTABLE(:A) ==> COUNTABLE(:A list)`,
  ("@binding:Library/card.ml:3041:4:COUNTABLE_LIST:0", {miz|COUNTABLE (:A) ==> COUNTABLE (:(A)list) by (MP_TAC (ISPEC `(:A)` COUNTABLE_LIST_GEN) THEN REWRITE_TAC [IN_UNIV; SET_RULE `{x | T} = UNIV`]);
|miz}));;

let COUNTABLE_FINITE_SUBSETS = Miz3_inline.prove
 (`!s:A->bool. COUNTABLE(s) ==> COUNTABLE {t | t SUBSET s /\ FINITE t}`,
  ("@binding:Library/card.ml:3046:4:COUNTABLE_FINITE_SUBSETS:0", {miz|!(s:A->bool). (COUNTABLE s ==> COUNTABLE {t | t SUBSET s /\ FINITE t})
proof
  let s be A->bool;
  {v' | v' SUBSET (:num) /\ FINITE v'} =_c (:num) [sufficient4] by SIMP_TAC [CARD_EQ_FINITE_SUBSETS; num_INFINITE];
  {v' | v' SUBSET (:num) /\ FINITE v'} <=_c (:num) [sufficient3] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient4;
  {u | u SUBSET s /\ FINITE u} <=_c {v' | v' SUBSET (:num) /\ FINITE v'}
  ==> {t | t SUBSET s /\ FINITE t} <=_c (:num) [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient3;
  s <=_c (:num) ==> {t | t SUBSET s /\ FINITE t} <=_c (:num) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_FINITE_SUBSETS)), sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let CARD_EQ_REAL_SEQUENCES = Miz3_inline.prove
 (`(:num->real) =_c (:real)`,
  ("@binding:Library/card.ml:3055:4:CARD_EQ_REAL_SEQUENCES:0", {miz|(:num->real) =_c (:real)
proof
  (:num#num->bool) =_c (:num->bool) /\ (:num->bool) =_c (:real) [sufficient5] by ASM_SIMP_TAC
    [CARD_FUNSPACE_CONG;
    CARD_EQ_REFL;
    ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EQ_REAL;
    REWRITE_RULE [MUL_C_UNIV] CARD_SQUARE_NUM];
  (:num#num->bool) =_c (:real) [sufficient4] by TRANS_TAC CARD_EQ_TRANS `(:num->bool)`, sufficient5;
  (:num->num->bool) =_c (:num#num->bool) /\ (:num#num->bool) =_c (:real) [sufficient3] by ASM_SIMP_TAC [CARD_FUNSPACE_CURRY], sufficient4;
  (:num->num->bool) =_c (:real) [sufficient2] by TRANS_TAC CARD_EQ_TRANS `(:num#num->bool)`, sufficient3;
  (:num->real) =_c (:num->num->bool) /\ (:num->num->bool) =_c (:real) [sufficient] by ASM_SIMP_TAC [CARD_FUNSPACE_CONG; CARD_EQ_REFL; CARD_EQ_REAL], sufficient2;
qed by TRANS_TAC CARD_EQ_TRANS `(:num->num->bool)`, sufficient;
|miz}));;

let CARD_EQ_COUNTABLE_SUBSETS_SUBREAL = Miz3_inline.prove
 (`!s:A->bool. INFINITE s /\ s <=_c (:real)
               ==> {t | t SUBSET s /\ COUNTABLE t} =_c (:real)`,
  ("@binding:Library/card.ml:3066:4:CARD_EQ_COUNTABLE_SUBSETS_SUBREAL:0", {miz|!(s:A->bool). (INFINITE s /\ s <=_c (:real)
==> {t | t SUBSET s /\ COUNTABLE t} =_c (:real))
proof
  let s be A->bool;
  assume INFINITE s /\ s <=_c (:real) [hyp];
  INFINITE s [part] by MESON_TAC, hyp;
  s <=_c (:real) [part2] by MESON_TAC, hyp;
  (:bool) <=_c s /\ s <=_c (:bool) ^_c (:num) [sufficient9]
  proof
    thus (:bool) <=_c s
    proof
      FINITE (:bool) /\ INFINITE s [sufficient13] by ASM_REWRITE_TAC [FINITE_BOOL], part;
    qed by MATCH_MP_TAC CARD_LE_FINITE_INFINITE, sufficient13;
    thus s <=_c (:bool) ^_c (:num)
    proof
      (:real) =_c (:bool) ^_c (:num) [sufficient12] by (TRANS_TAC CARD_EQ_TRANS `(:num->bool)` THEN REWRITE_TAC [CARD_EQ_REAL; CARD_EXP_UNIV; CARD_EQ_REFL]), part, part2;
      (:real) <=_c (:bool) ^_c (:num) [sufficient11] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient12;
      s <=_c (:real) /\ (:real) <=_c (:bool) ^_c (:num) [sufficient10] by ASM_REWRITE_TAC [], part, part2, sufficient11;
    qed by TRANS_TAC CARD_LE_TRANS `(:real)`, part, part2, sufficient10;
  end;
  INFINITE (:num) /\ (:bool) <=_c s /\ s <=_c (:bool) ^_c (:num) [sufficient8] by REWRITE_TAC [num_INFINITE], sufficient9;
  s ^_c (:num) =_c (:bool) ^_c (:num) [sufficient7] by MATCH_MP_TAC CARD_EXP_ABSORB, sufficient8;
  s ^_c (:num) =_c (:num->bool) [sufficient6] by REWRITE_TAC [GSYM CARD_EXP_UNIV], sufficient7;
  s ^_c (:num) =_c (:num->bool) /\ (:num->bool) =_c (:real) [sufficient5] by REWRITE_TAC [ONCE_REWRITE_RULE [CARD_EQ_SYM] CARD_EQ_REAL], sufficient6;
  s ^_c (:num) =_c (:real) [sufficient4] by TRANS_TAC CARD_EQ_TRANS `(:num->bool)`, part, part2, sufficient5;
  {k | k SUBSET s /\ k <=_c (:num)} =_c s ^_c (:num)
  ==> {t | t SUBSET s /\ t <=_c (:num)} =_c (:real) [sufficient3] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS), sufficient4;
  (if (:num) <=_c s
   then {k | k SUBSET s /\ k <=_c (:num)} =_c s ^_c (:num)
   else {k | k SUBSET s /\ k <=_c (:num)} =_c (:bool) ^_c s)
  ==> {t | t SUBSET s /\ t <=_c (:num)} =_c (:real) [sufficient2] by ASM_REWRITE_TAC [GSYM INFINITE_CARD_LE], part, part2, sufficient3;
  {t | t SUBSET s /\ t <=_c (:num)} =_c (:real) [sufficient] by FIRST_ASSUM
    ((o) ((o) MP_TAC (ISPEC `(:num)`))
       (MATCH_MP CARD_EQ_LIMITED_POWERSET)), part, part2, sufficient2;
qed by REWRITE_TAC [COUNTABLE; ge_c], sufficient;
|miz}));;

let CARD_EQ_COUNTABLE_SUBSETS_REAL = Miz3_inline.prove
 (`{s:real->bool | COUNTABLE s} =_c (:real)`,
  ("@binding:Library/card.ml:3085:4:CARD_EQ_COUNTABLE_SUBSETS_REAL:0", {miz|{s | (COUNTABLE :(real->bool)->bool) s} =_c (:real) by (MP_TAC (ISPEC `(:real)` CARD_EQ_COUNTABLE_SUBSETS_SUBREAL) THEN REWRITE_TAC [SUBSET_UNIV; CARD_LE_REFL; real_INFINITE]);
|miz}));;

let CARD_LE_RESTRICTED_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool k.
        {f | IMAGE f s SUBSET t /\
             {x | ~(f x = k x)} SUBSET s /\
             FINITE {x | ~(f x = k x)}}
        <=_c {u | u SUBSET (s CROSS t) /\ FINITE u}`,
  ("@binding:Library/card.ml:3090:4:CARD_LE_RESTRICTED_FUNSPACE:0", {miz|!s t k.
    {(f :A->B) | IMAGE (f :A->B) s SUBSET t /\
                 {x | ~((f :A->B) x = k x)} SUBSET s /\
                 FINITE {x | ~((f :A->B) x = k x)}} <=_c
    {u | u SUBSET s CROSS t /\ FINITE u} [1]
proof
  !k s t.
      {(f :A->B) | IMAGE (f :A->B) s SUBSET t /\
                   {x | ~((f :A->B) x = k x)} SUBSET s /\
                   FINITE {x | ~((f :A->B) x = k x)}} <=_c
      {u | u SUBSET s CROSS t /\ FINITE u} [2]
  proof
    let k be A->B;
    let s be A->bool;
    let t be B->bool;
    !f.
    IMAGE f s SUBSET t /\
    {x | ~(f x = k x)} SUBSET s /\
    FINITE {x | ~(f x = k x)}
    ==> f IN
    IMAGE (\u x. if ?y. x,y IN u then @y. x,y IN u else k x)
    {u | u SUBSET s CROSS t /\ FINITE u} [3]
    proof
      let f be A->B;
      FINITE {x | ~(f x = k x)}
      ==> {x | ~(f x = k x)} SUBSET s
      ==> IMAGE f s SUBSET t
      ==> f IN
          IMAGE (\u x. if ?y. x,y IN u then @y. x,y IN u else k x)
          {u | u SUBSET s CROSS t /\ FINITE u} [4]
      proof
        assume FINITE {x | ~(f x = k x)} [5];
        assume {x | ~(f x = k x)} SUBSET s [6];
        assume IMAGE f s SUBSET t [7];
        !x.
            f x =
            (if ?y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             else k x) [8]
        proof
          let x be A;
          f x = k x
          ==> f x =
              (if ~(f x = k x)
               then @y. y = f x /\ ~(f x = k x)
               else k x) [9]
          proof
            assume f x = k x [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,10;
          ~(f x = k x)
          ==> f x =
              (if ~(f x = k x)
               then @y. y = f x /\ ~(f x = k x)
               else k x) [11]
          proof
            assume ~(f x = k x) [12];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,12;
          f x =
          (if ~(f x = k x) then @y. y = f x /\ ~(f x = k x) else k x) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(f:A->B) x = k x")),7,6,5,9,11;
          f x =
          (if ?y x'. (x = x' /\ y = f x') /\ ~(f x' = k x')
           then @y. ?x'. (x = x' /\ y = f x') /\ ~(f x' = k x')
           else k x) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1; UNWIND_THM2]),7,6,5,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; PAIR_EQ]),7,6,5,14;
        f =
        (\x.
             if ?y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             else k x) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),7,6,5,8;
        !x. ~(f x = k x) ==> x IN s /\ f x IN t [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),7,6,5;
        IMAGE (\x. x,f x) {x | ~(f x = k x)} SUBSET s CROSS t [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_CROSS]),7,6,5,16;
        f =
        (\x.
             if ?y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             else k x) /\
        IMAGE (\x. x,f x) {x | ~(f x = k x)} SUBSET s CROSS t [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,6,5,15,17;
        f =
        (\x.
             if ?y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
             else k x) /\
        IMAGE (\x. x,f x) {x | ~(f x = k x)} SUBSET s CROSS t /\
        FINITE (IMAGE (\x. x,f x) {x | ~(f x = k x)}) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE]),7,6,5,18;
        ?x.
            f = (\x'. if ?y. x',y IN x then @y. x',y IN x else k x') /\
            x SUBSET s CROSS t /\
            FINITE x [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (\\x. x,(f:A->B) x) {x | ~(f x = k x)}")),7,6,5,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]),7,6,5,20;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    !x.
    x IN
    {f | IMAGE f s SUBSET t /\
    {x | ~(f x = k x)} SUBSET s /\
    FINITE {x | ~(f x = k x)}}
    ==> x IN
    IMAGE (\u x. if ?y. x,y IN u then @y. x,y IN u else k x)
    {u | u SUBSET s CROSS t /\ FINITE u} [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_GSPEC]),3;
    {f | IMAGE f s SUBSET t /\
    {x | ~(f x = k x)} SUBSET s /\
    FINITE {x | ~(f x = k x)}} SUBSET
    IMAGE (\u x. if ?y. x,y IN u then @y. x,y IN u else k x)
    {u | u SUBSET s CROSS t /\ FINITE u} [22]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SUBSET]),21;
    ?f.
    {f | IMAGE f s SUBSET t /\
    {x | ~(f x = k x)} SUBSET s /\
    FINITE {x | ~(f x = k x)}} SUBSET
    IMAGE f {u | u SUBSET s CROSS t /\ FINITE u} [23]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\u:(A#B)->bool x. if ?y. (x,y) IN u then @y. (x,y) IN u else k x")),22;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"!(f:A->B) s t. t SUBSET IMAGE f s ==> t <=_c s\"),\n      (then_\n         (then_\n            (then_ (REPEAT GEN_TAC)\n               (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET))))\n            (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)))\n         (REWRITE_TAC [CARD_LE_IMAGE]))) in\nMATCH_MP_TAC lemma"),23;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COUNTABLE_RESTRICTED_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool k.
        COUNTABLE s /\ COUNTABLE t
        ==> COUNTABLE {f | IMAGE f s SUBSET t /\
                           {x | ~(f x = k x)} SUBSET s /\
                           FINITE {x | ~(f x = k x)}}`,
  ("@binding:Library/card.ml:3116:4:COUNTABLE_RESTRICTED_FUNSPACE:0", {miz|!(s:A->bool) (t:B->bool) k. (COUNTABLE s /\ COUNTABLE t
==> COUNTABLE
    {f | IMAGE f s SUBSET t /\
         {x | ~(f x = k x)} SUBSET s /\
         FINITE {x | ~(f x = k x)}})
proof
  let s be A->bool;
  let t be B->bool;
  let k be A->B;
  assume COUNTABLE s /\ COUNTABLE t [hyp];
  COUNTABLE {u | u SUBSET s CROSS t /\ FINITE u} [sufficient2] by ASM_SIMP_TAC [COUNTABLE_FINITE_SUBSETS; COUNTABLE_CROSS; COUNTABLE_IMAGE], hyp;
  {f | IMAGE f s SUBSET t /\
       {x | ~(f x = k x)} SUBSET s /\
       FINITE {x | ~(f x = k x)}} <=_c
  {u | u SUBSET s CROSS t /\ FINITE u}
  ==> COUNTABLE
      {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_COUNTABLE), sufficient2;
qed by W
  ((o) ((o) ((o) MP_TAC (PART_MATCH lhand CARD_LE_RESTRICTED_FUNSPACE)) rand)
     snd), hyp, sufficient;
|miz}));;

let CARD_LE_RESTRICTED_FUNSPACE_INFINITE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) k.
        INFINITE s /\ ~(t = {})
        ==> {f | IMAGE f s SUBSET t /\
                 {x | ~(f x = k x)} SUBSET s /\
                 FINITE {x | ~(f x = k x)}} <=_c
            s *_c t`,
  ("@binding:Library/card.ml:3127:4:CARD_LE_RESTRICTED_FUNSPACE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool) k. (INFINITE s /\ ~(t = {})
==> {f | IMAGE f s SUBSET t /\
         {x | ~(f x = k x)} SUBSET s /\
         FINITE {x | ~(f x = k x)}} <=_c
    s *_c t)
proof
  let s be A->bool;
  let t be B->bool;
  let k be A->B;
  assume INFINITE s /\ ~(t = {}) [hyp];
  INFINITE (s CROSS t) [sufficient5] by ASM_REWRITE_TAC [INFINITE_CROSS_EQ], hyp;
  {u | u SUBSET s CROSS t /\ FINITE u} =_c s CROSS t [sufficient4] by MATCH_MP_TAC CARD_EQ_FINITE_SUBSETS, sufficient5;
  {u | u SUBSET s CROSS t /\ FINITE u} =_c s *_c t [sufficient3] by REWRITE_TAC [mul_c; GSYM CROSS], sufficient4;
  {u | u SUBSET s CROSS t /\ FINITE u} <=_c s *_c t [sufficient2] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient3;
  {f | IMAGE f s SUBSET t /\
       {x | ~(f x = k x)} SUBSET s /\
       FINITE {x | ~(f x = k x)}} <=_c
  {u | u SUBSET s CROSS t /\ FINITE u}
  ==> {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} <=_c
      s *_c t [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS), sufficient2;
qed by W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH lhand CARD_LE_RESTRICTED_FUNSPACE)) lhand)
     snd), hyp, sufficient;
|miz}));;

let CARD_EQ_RESTRICTED_FUNSPACE_INFINITE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) k.
        INFINITE s /\ ~(?a. t SUBSET {a}) /\ IMAGE k s SUBSET t
        ==> {f | IMAGE f s SUBSET t /\
                 {x | ~(f x = k x)} SUBSET s /\
                 FINITE {x | ~(f x = k x)}} =_c
            s *_c t`,
  ("@binding:Library/card.ml:3141:4:CARD_EQ_RESTRICTED_FUNSPACE_INFINITE:0", {miz|!(s:A->bool) (t:B->bool) k. (INFINITE s /\ ~(exists a. t SUBSET {a}) /\ IMAGE k s SUBSET t
==> {f | IMAGE f s SUBSET t /\
         {x | ~(f x = k x)} SUBSET s /\
         FINITE {x | ~(f x = k x)}} =_c
    s *_c t)
proof
  let s be A->bool;
  let t be B->bool;
  let k be A->B;
  assume INFINITE s /\ ~(exists a. t SUBSET {a}) /\ IMAGE k s SUBSET t [hyp];
  {f | IMAGE f s SUBSET t /\
       {x | ~(f x = k x)} SUBSET s /\
       FINITE {x | ~(f x = k x)}} <=_c
  s *_c t /\
  s *_c t <=_c
  {f | IMAGE f s SUBSET t /\
       {x | ~(f x = k x)} SUBSET s /\
       FINITE {x | ~(f x = k x)}} [sufficient]
  proof
    thus {f | IMAGE f s SUBSET t /\
         {x | ~(f x = k x)} SUBSET s /\
         FINITE {x | ~(f x = k x)}} <=_c
    s *_c t
    proof
      INFINITE s /\ ~(t = {}) [sufficient11] by ASM SET_TAC [], hyp;
    qed by MATCH_MP_TAC CARD_LE_RESTRICTED_FUNSPACE_INFINITE, sufficient11;
    thus s *_c t <=_c
    {f | IMAGE f s SUBSET t /\
         {x | ~(f x = k x)} SUBSET s /\
         FINITE {x | ~(f x = k x)}}
    proof
      s <=_c
      {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} /\
      t <=_c
      {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} [sufficient3]
      proof
        thus s <=_c
        {f | IMAGE f s SUBSET t /\
             {x | ~(f x = k x)} SUBSET s /\
             FINITE {x | ~(f x = k x)}}
        proof
          forall x. exists y. y IN t /\ ~(k x = y) [first2] by ASM SET_TAC [], hyp;
          (forall x. exists y. y IN t /\ ~(k x = y))
          ==> s <=_c
              {f | IMAGE f s SUBSET t /\
                   {x | ~(f x = k x)} SUBSET s /\
                   FINITE {x | ~(f x = k x)}} [second2]
          proof
            now [sufficient8]
              let f be A->B;
              assume forall x. f x IN t [hyp3];
              assume forall x. ~(k x = f x) [hyp4];
              thus exists f.
                  (forall x.
                       x IN s
                       ==> f x IN
                           {f | IMAGE f s SUBSET t /\
                                {x | ~(f x = k x)} SUBSET s /\
                                FINITE {x | ~(f x = k x)}}) /\
                  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
              proof
                take \a x. if x = a then f x else k x;
                (forall x.
                     x IN s
                     ==> (forall x'. x' IN s ==> (if x' = x then f x' else k x') IN t) /\
                         (forall x'.
                              ~((if x' = x then f x' else k x') = k x') ==> x' IN s) /\
                         FINITE {x' | ~((if x' = x then f x' else k x') = k x')}) /\
                (forall x y.
                     x IN s /\
                     y IN s /\
                     (\x'. if x' = x then f x' else k x') =
                     (\x. if x = y then f x else k x)
                     ==> x = y) [sufficient9]
                proof
                  thus forall x.
                      x IN s
                      ==> (forall x'. x' IN s ==> (if x' = x then f x' else k x') IN t) /\
                          (forall x'.
                               ~((if x' = x then f x' else k x') = k x') ==> x' IN s) /\
                          FINITE {x' | ~((if x' = x then f x' else k x') = k x')}
                  proof
                    now [sufficient10]
                      let a be A;
                      thus a IN s
                      ==> (forall x'. x' IN s ==> (if x' = a then f x' else k x') IN t) /\
                          (forall x'. ~((if x' = a then f x' else k x') = k x') ==> x' IN s) /\
                          FINITE {x' | ~((if x' = a then f x' else k x') = k x')} by then_
                        (then_
                           (then_
                              (then_
                                 (then_ STRIP_TAC
                                    (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])))
                                 (MATCH_MP_TAC FINITE_SUBSET)) (EXISTS_TAC `{a:A}`))
                           (REWRITE_TAC [FINITE_SING])) (ASM SET_TAC []), hyp, hyp3, hyp4;
                    end;
                  qed by X_GEN_TAC `a:A`, hyp, hyp3, hyp4, sufficient10;
                  thus forall x y.
                      x IN s /\
                      y IN s /\
                      (\x'. if x' = x then f x' else k x') =
                      (\x. if x = y then f x else k x)
                      ==> x = y by ASM SET_TAC [], hyp, hyp3, hyp4;
                end;
              qed by REWRITE_TAC [IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE], sufficient9;
            end;
            (exists y. (forall x. y x IN t) /\ (forall x. ~(k x = y x)))
            ==> (exists f.
                     (forall x.
                          x IN s
                          ==> f x IN
                              {f | IMAGE f s SUBSET t /\
                                   {x | ~(f x = k x)} SUBSET s /\
                                   FINITE {x | ~(f x = k x)}}) /\
                     (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), hyp, sufficient8;
          qed by REWRITE_TAC [FORALL_AND_THM; le_c; SKOLEM_THM], sufficient7;
        qed by SUBGOAL_THEN `!x:A. ?y:B. y IN t /\ ~(k x = y)` MP_TAC, hyp, first2, second2;
        thus t <=_c
        {f | IMAGE f s SUBSET t /\
             {x | ~(f x = k x)} SUBSET s /\
             FINITE {x | ~(f x = k x)}}
        proof
          exists a. a IN s [first] by ASM_MESON_TAC [MEMBER_NOT_EMPTY; FINITE_EMPTY; INFINITE], hyp;
          now [second]
            let a be A;
            assume a IN s [hyp2];
            thus t <=_c
            {f | IMAGE f s SUBSET t /\
                 {x | ~(f x = k x)} SUBSET s /\
                 FINITE {x | ~(f x = k x)}}
            proof
              exists f.
                  (forall x.
                       x IN t
                       ==> f x IN
                           {f | IMAGE f s SUBSET t /\
                                {x | ~(f x = k x)} SUBSET s /\
                                FINITE {x | ~(f x = k x)}}) /\
                  (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y) [sufficient4]
              proof
                take \b x. if x = a then b else k x;
                (forall x.
                     x IN t
                     ==> (forall x'. x' IN s ==> (if x' = a then x else k x') IN t) /\
                         (forall x'.
                              ~((if x' = a then x else k x') = k x') ==> x' IN s) /\
                         FINITE {x' | ~((if x' = a then x else k x') = k x')}) /\
                (forall x y.
                     x IN t /\
                     y IN t /\
                     (\x'. if x' = a then x else k x') = (\x. if x = a then y else k x)
                     ==> x = y) [sufficient5]
                proof
                  thus forall x.
                      x IN t
                      ==> (forall x'. x' IN s ==> (if x' = a then x else k x') IN t) /\
                          (forall x'. ~((if x' = a then x else k x') = k x') ==> x' IN s) /\
                          FINITE {x' | ~((if x' = a then x else k x') = k x')}
                  proof
                    now [sufficient6]
                      let b be B;
                      thus b IN t
                      ==> (forall x. x IN s ==> (if x = a then b else k x) IN t) /\
                          (forall x. ~((if x = a then b else k x) = k x) ==> x IN s) /\
                          FINITE {x | ~((if x = a then b else k x) = k x)} by then_
                        (then_
                           (then_
                              (then_
                                 (then_ STRIP_TAC
                                    (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])))
                                 (MATCH_MP_TAC FINITE_SUBSET)) (EXISTS_TAC `{a:A}`))
                           (REWRITE_TAC [FINITE_SING])) (ASM SET_TAC []), hyp, hyp2;
                    end;
                  qed by X_GEN_TAC `b:B`, hyp, hyp2, sufficient6;
                  thus forall x y.
                      x IN t /\
                      y IN t /\
                      (\x'. if x' = a then x else k x') = (\x. if x = a then y else k x)
                      ==> x = y by ASM SET_TAC [], hyp, hyp2;
                end;
              qed by REWRITE_TAC [IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE], sufficient5;
            qed by REWRITE_TAC [le_c], sufficient4;
          end;
        qed by SUBGOAL_THEN `?a:A. a IN s` STRIP_ASSUME_TAC, hyp, first, second;
      end;
      (INFINITE s \/ INFINITE t) /\
      s <=_c
      {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} /\
      t <=_c
      {f | IMAGE f s SUBSET t /\
           {x | ~(f x = k x)} SUBSET s /\
           FINITE {x | ~(f x = k x)}} [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
    qed by MATCH_MP_TAC CARD_MUL2_ABSORB_LE_ALT, sufficient2;
  end;
qed by REWRITE_TAC [GSYM CARD_LE_ANTISYM], sufficient;
|miz}));;

let CARD_EQ_FUNSPACE = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) k.
        {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s} =_c
        t ^_c s`,
  ("@binding:Library/card.ml:3169:4:CARD_EQ_FUNSPACE:0", {miz|!(s:A->bool) (t:B->bool) k. ({f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s} =_c t ^_c s)
proof
  forall s t k.
      {(f :A->B) | (forall x. x IN s ==> (f :A->B) x IN t) /\
                   (forall x. ~((f :A->B) x = k x) ==> x IN s)} =_c
      {(f :A->B) | (forall x. x IN s ==> (f :A->B) x IN t) /\
                   (forall x. ~(x IN s) ==> (f :A->B) x = (@y. false))} [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    let k be A->B;
    exists f g.
        (forall x.
             x IN
             {f | (forall x. x IN s ==> f x IN t) /\
                  (forall x. ~(f x = k x) ==> x IN s)}
             ==> f x IN
                 {f | (forall x. x IN s ==> f x IN t) /\
                      (forall x. ~(x IN s) ==> f x = (@y. false))} /\
                 g (f x) = x) /\
        (forall y.
             y IN
             {f | (forall x. x IN s ==> f x IN t) /\
                  (forall x. ~(x IN s) ==> f x = (@y. false))}
             ==> g y IN
                 {f | (forall x. x IN s ==> f x IN t) /\
                      (forall x. ~(f x = k x) ==> x IN s)} /\
                 f (g y) = y) [sufficient2]
    proof
      take (\(f :A->B). \x. if x IN s then f x else ARB);
      take \f x. if x IN s then f x else k x;
      (forall x.
           (forall x'. x' IN s ==> x x' IN t) /\
           (forall x'. ~(x x' = k x') ==> x' IN s)
           ==> ((forall x'.
                     x' IN s ==> (if x' IN s then x x' else @x. false) IN t) /\
                (forall x'.
                     ~(x' IN s)
                     ==> (if x' IN s then x x' else @x. false) = (@y. false))) /\
               (\x'.
                    if x' IN s
                    then if x' IN s then x x' else @x. false
                    else k x') =
               x) /\
      (forall y.
           (forall x. x IN s ==> y x IN t) /\
           (forall x. ~(x IN s) ==> y x = (@y. false))
           ==> ((forall x. x IN s ==> (if x IN s then y x else k x) IN t) /\
                (forall x. ~((if x IN s then y x else k x) = k x) ==> x IN s)) /\
               (\x.
                    if x IN s then if x IN s then y x else k x else @x. false) =
               y) [sufficient3] by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC []);
    qed by REWRITE_TAC [IN_ELIM_THM; ARB], sufficient3;
  qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient2;
qed by REWRITE_TAC [exp_c; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality properties of Cartesian products.                             *)
(* ------------------------------------------------------------------------- *)

let CARTESIAN_PRODUCT_CONST = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
        cartesian_product t (\i. s) = s ^_c t`,
  ("@binding:Library/card.ml:3184:4:CARTESIAN_PRODUCT_CONST:0", {miz|!(s:A->bool) (t:B->bool). (cartesian_product t (\i. s) = s ^_c t) by (REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM; cartesian_product; exp_c; ARB] THEN SET_TAC []);
|miz}));;

let CARD_LE_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(s:K->A->bool) (t:K->B->bool) k.
        (!i. i IN k ==> s i <=_c t i)
        ==> cartesian_product k s <=_c cartesian_product k t`,
  ("@binding:Library/card.ml:3190:4:CARD_LE_CARTESIAN_PRODUCT:0", {miz|(!(s :K->A->bool).
 (!(t :K->B->bool).
  !k.
      (!i. i IN k ==> s i <=_c t i)
      ==> cartesian_product k s <=_c cartesian_product k t)) [1]
proof
  (!(s :K->A->bool).
   !k (t :K->B->bool).
       (!i. i IN k ==> s i <=_c (t :K->B->bool) i)
       ==> cartesian_product k s <=_c
           cartesian_product k (t :K->B->bool)) [2]
  proof
    let s be K->A->bool;
    let k be K->bool;
    let t be K->B->bool;
    !f.
    (!i.
    i IN k
    ==> (!x. x IN s i ==> f i x IN t i) /\
       (!x y. x IN s i /\ y IN s i /\ f i x = f i y ==> x = y))
    ==> (?f.
       (!x.
            x IN cartesian_product k s ==> f x IN cartesian_product k t) /\
       (!x y.
            x IN cartesian_product k s /\
            y IN cartesian_product k s /\
            f x = f y
            ==> x = y)) [3]
    proof
      let f be K->A->B;
      (!i.
           i IN k
           ==> (!x. x IN s i ==> f i x IN t i) /\
               (!x y. x IN s i /\ y IN s i /\ f i x = f i y ==> x = y))
      ==> (?f.
               (!x.
                    x IN cartesian_product k s
                    ==> f x IN cartesian_product k t) /\
               (!x y.
                    x IN cartesian_product k s /\
                    y IN cartesian_product k s /\
                    f x = f y
                    ==> x = y)) [4]
      proof
        assume !i.
                   i IN k
                   ==> (!x. x IN s i ==> f i x IN t i) /\
                       (!x y.
                            x IN s i /\ y IN s i /\ f i x = f i y
                            ==> x = y) [5];
        !x.
            (!x'. ~(x' IN k) ==> x x' = ARB) /\
            (!i. i IN k ==> x i IN s i)
            ==> (!x'.
                     ~(x' IN k)
                     ==> (if x' IN k then f x' (x x') else ARB) = ARB) /\
                (!i.
                     i IN k
                     ==> (if i IN k then f i (x i) else ARB) IN t i) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),5;
        !x.
            x IN cartesian_product k s
            ==> (\i. if i IN k then f i (x i) else ARB) IN
                cartesian_product k t [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [cartesian_product; IN_ELIM_THM; EXTENSIONAL]),5,6;
        !x y.
            (\i. if i IN k then f i (x i) else ARB) =
            (\i. if i IN k then f i (y i) else ARB)
            ==> y IN cartesian_product k s
            ==> x IN cartesian_product k s
            ==> x = y [8]
        proof
          let x y be K->A;
          assume (\i. if i IN k then f i (x i) else ARB) =
                 (\i. if i IN k then f i (y i) else ARB) [9];
          assume y IN cartesian_product k s [10];
          assume x IN cartesian_product k s [11];
          !i. i IN k ==> x i = y i [12]
          proof
            let i be K;
            i IN k ==> x i = y i [13]
            proof
              assume i IN k [14];
              i IN k
              ==> (!x'.
                       (if x' IN k then f x' (x x') else ARB) =
                       (if x' IN k then f x' (y x') else ARB))
              ==> x i = y i [15]
              proof
                assume i IN k [16];
                assume !x'.
                           (if x' IN k then f x' (x x') else ARB) =
                           (if x' IN k then f x' (y x') else ARB) [17];
                i IN k
                ==> EXTENSIONAL k y /\ (!i. i IN k ==> y i IN s i)
                ==> EXTENSIONAL k x /\ (!i. i IN k ==> x i IN s i)
                ==> (i IN k
                     ==> (!x. x IN s i ==> f i x IN t i) /\
                         (!x y.
                              x IN s i /\ y IN s i /\ f i x = f i y
                              ==> x = y))
                ==> (if i IN k then f i (x i) else ARB) =
                    (if i IN k then f i (y i) else ARB)
                ==> x i = y i [18]
                proof
                  assume i IN k [19];
                  assume EXTENSIONAL k y /\ (!i. i IN k ==> y i IN s i) [20];
                  assume EXTENSIONAL k x /\ (!i. i IN k ==> x i IN s i) [21];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),21,20,19;
                (i IN k
                 ==> (!x. x IN s i ==> f i x IN t i) /\
                     (!x y.
                          x IN s i /\ y IN s i /\ f i x = f i y
                          ==> x = y))
                ==> (if i IN k then f i (x i) else ARB) =
                    (if i IN k then f i (y i) else ARB)
                ==> x i = y i [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [cartesian_product; IN_ELIM_THM])),11,10,16,18;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:K"))))),5,11,10,17,16,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM])),5,11,10,9,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),5,11,10,9,13;
          x IN cartesian_product k s /\
          y IN cartesian_product k s /\
          (!i. i IN k ==> x i = y i) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,11,10,9,12;
          ?k s.
              x IN cartesian_product k s /\
              y IN cartesian_product k s /\
              (!i. i IN k ==> x i = y i) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "k:K->bool"; parse_term "s:K->A->bool"]),5,11,10,9,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS),5,11,10,9,24;
        !x y.
            x IN cartesian_product k s /\
            y IN cartesian_product k s /\
            (\i. if i IN k then f i (x i) else ARB) =
            (\i. if i IN k then f i (y i) else ARB)
            ==> x = y [25]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,8;
        (!x.
             x IN cartesian_product k s
             ==> (\i. if i IN k then f i (x i) else ARB) IN
                 cartesian_product k t) /\
        (!x y.
             x IN cartesian_product k s /\
             y IN cartesian_product k s /\
             (\i. if i IN k then f i (x i) else ARB) =
             (\i. if i IN k then f i (y i) else ARB)
             ==> x = y) [26]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,7,25;
        (!x.
             x IN cartesian_product k s
             ==> (\g i. if i IN k then f i (g i) else ARB) x IN
                 cartesian_product k t) /\
        (!x y.
             x IN cartesian_product k s /\
             y IN cartesian_product k s /\
             (\g i. if i IN k then f i (g i) else ARB) x =
             (\g i. if i IN k then f i (g i) else ARB) y
             ==> x = y) [27]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),5,26;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "\\g i. if i IN k then (f:K->A->B) i ((g:K->A) i) else ARB")),5,27;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    (!i.
    ?f.
    i IN k
    ==> (!x. x IN s i ==> f x IN t i) /\
       (!x y. x IN s i /\ y IN s i /\ f x = f y ==> x = y))
    ==> (?f.
    (!x. x IN cartesian_product k s ==> f x IN cartesian_product k t) /\
    (!x y.
        x IN cartesian_product k s /\
        y IN cartesian_product k s /\
        f x = f y
        ==> x = y)) [28]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM]),3;
    (!i.
    i IN k
    ==> (?f.
        (!x. x IN s i ==> f x IN t i) /\
        (!x y. x IN s i /\ y IN s i /\ f x = f y ==> x = y)))
    ==> (?f.
    (!x. x IN cartesian_product k s ==> f x IN cartesian_product k t) /\
    (!x y.
        x IN cartesian_product k s /\
        y IN cartesian_product k s /\
        f x = f y
        ==> x = y)) [29]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [RIGHT_IMP_EXISTS_THM]),28;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c]),29;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_EQ_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(s:K->A->bool) (t:K->B->bool) k.
        (!i. i IN k ==> s i =_c t i)
        ==> cartesian_product k s =_c cartesian_product k t`,
  ("@binding:Library/card.ml:3210:4:CARD_EQ_CARTESIAN_PRODUCT:0", {miz|!(s:K->A->bool) (t:K->B->bool) k. ((forall i. i IN k ==> s i =_c t i)
==> cartesian_product k s =_c cartesian_product k t) by SIMP_TAC [GSYM CARD_LE_ANTISYM; CARD_LE_CARTESIAN_PRODUCT];
|miz}));;

let CARD_LE_CARTESIAN_PRODUCT_SUBINDEX = Miz3_inline.prove
 (`!(s:K->A->bool) k l.
        k SUBSET l /\ ~(cartesian_product l s = {})
        ==> cartesian_product k s <=_c cartesian_product l s`,
  ("@binding:Library/card.ml:3216:4:CARD_LE_CARTESIAN_PRODUCT_SUBINDEX:0", {miz|!(s:K->A->bool) k l. (k SUBSET l /\ ~(cartesian_product l s = {})
==> cartesian_product k s <=_c cartesian_product l s)
proof
  let s be K->A->bool;
  let k l be K->bool;
  assume k SUBSET l /\ ~(cartesian_product l s = {}) [hyp];
  k SUBSET l [part] by MESON_TAC, hyp;
  ~(cartesian_product l s = {}) [part2] by MESON_TAC, hyp;
  now [sufficient6]
    let z be K->A;
    thus (forall x. ~(x IN l) ==> z x = ARB) /\
    (forall i. i IN l ==> z i IN s i)
    ==> (forall x.
             (forall x'. ~(x' IN k) ==> x x' = ARB) /\
             (forall i. i IN k ==> x i IN s i)
             ==> (exists x'.
                      x = (\i. if i IN k then x' i else ARB) /\
                      (forall x. ~(x IN l) ==> x' x = ARB) /\
                      (forall i. i IN l ==> x' i IN s i)))
    proof
      assume (forall x. ~(x IN l) ==> z x = ARB) /\
      (forall i. i IN l ==> z i IN s i) [hyp2];
      forall x. ~(x IN l) ==> z x = ARB [part3] by MESON_TAC, hyp2;
      forall i. i IN l ==> z i IN s i [part4] by MESON_TAC, hyp2;
      let x be K->A;
      assume (forall x'. ~(x' IN k) ==> x x' = ARB) /\
      (forall i. i IN k ==> x i IN s i) [hyp3];
      forall x'. ~(x' IN k) ==> x x' = ARB [part5] by MESON_TAC, hyp3;
      forall i. i IN k ==> x i IN s i [part6] by MESON_TAC, hyp3;
      take \i. if i IN k then x i else z i;
    qed by (REWRITE_TAC [FUN_EQ_THM] THEN ASM SET_TAC []), part, part3, part4, part5, part6;
  end;
  forall x.
      (forall x'. ~(x' IN l) ==> x x' = ARB) /\
      (forall i. i IN l ==> x i IN s i)
      ==> (forall x.
               (forall x'. ~(x' IN k) ==> x x' = ARB) /\
               (forall i. i IN k ==> x i IN s i)
               ==> (exists x'.
                        x = (\i. if i IN k then x' i else ARB) /\
                        (forall x. ~(x IN l) ==> x' x = ARB) /\
                        (forall i. i IN l ==> x' i IN s i))) [sufficient5] by X_GEN_TAC `z:K->A`, part, sufficient6;
  (exists x. x IN cartesian_product l s)
  ==> cartesian_product k s SUBSET
      IMAGE (\f i. if i IN k then f i else ARB) (cartesian_product l s) [sufficient4] by REWRITE_TAC
    [cartesian_product;
    SUBSET;
    IN_ELIM_THM;
    IN_IMAGE;
    EXTENSIONAL;
    LEFT_IMP_EXISTS_THM], sufficient5;
  cartesian_product k s SUBSET
  IMAGE (\f i. if i IN k then f i else ARB) (cartesian_product l s) [sufficient3] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient4;
  cartesian_product k s <=_c
  IMAGE (\f i. if i IN k then f i else ARB) (cartesian_product l s) [sufficient2] by MATCH_MP_TAC CARD_LE_SUBSET, sufficient3;
  cartesian_product k s <=_c
  IMAGE (\f i. if i IN k then f i else ARB) (cartesian_product l s) /\
  IMAGE (\f i. if i IN k then f i else ARB) (cartesian_product l s) <=_c
  cartesian_product l s [sufficient] by REWRITE_TAC [CARD_LE_IMAGE], sufficient2;
qed by TRANS_TAC CARD_LE_TRANS
  `IMAGE (\(f:K->A) i. if i IN k then f i else ARB)
          (cartesian_product l s)`, part, part2, sufficient;
|miz}));;

let FINITE_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(s:K->A->bool) k.
        FINITE(cartesian_product k s) <=>
        cartesian_product k s = {} \/
        FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
        (!i. i IN k ==> FINITE(s i))`,
  ("@binding:Library/card.ml:3232:4:FINITE_CARTESIAN_PRODUCT:0", {miz|(!(s :K->A->bool).
 !k.
     FINITE (cartesian_product k s) =
     (cartesian_product k s = {} \/
      FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
      (!i. i IN k ==> FINITE (s i)))) [1]
proof
  !k (s :K->A->bool).
      FINITE (cartesian_product k (s :K->A->bool)) =
      (cartesian_product k (s :K->A->bool) = {} \/
       FINITE {i | i IN k /\ ~(?a. (s :K->A->bool) i SUBSET {a})} /\
       (!i. i IN k ==> FINITE ((s :K->A->bool) i))) [2]
  proof
    let k be K->bool;
    let s be K->A->bool;
    cartesian_product k s = {}
    ==> FINITE (cartesian_product k s) =
    (cartesian_product k s = {} \/
    FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
    (!i. i IN k ==> FINITE (s i))) [3]
    proof
      assume cartesian_product k s = {} [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FINITE_EMPTY]),4;
    ~(cartesian_product k s = {})
    ==> FINITE (cartesian_product k s) =
    (cartesian_product k s = {} \/
    FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
    (!i. i IN k ==> FINITE (s i))) [5]
    proof
      assume ~(cartesian_product k s = {}) [6];
      FINITE (cartesian_product k s)
      ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
          (!i. i IN k ==> FINITE (s i)) [7]
      proof
        assume FINITE (cartesian_product k s) [8];
        INFINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
        ==> INFINITE (cartesian_product k s) [9]
        proof
          assume INFINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [10];
          !l.
              {i | i IN k /\ ~(?a. s i SUBSET {a})} = l
              ==> INFINITE l
              ==> INFINITE (cartesian_product k s) [11]
          proof
            let l be K->bool;
            assume {i | i IN k /\ ~(?a. s i SUBSET {a})} = l [12];
            assume INFINITE l [13];
            ~((:bool) = {}) /\ (:num) <=_c l [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM INFINITE_CARD_LE; UNIV_NOT_EMPTY]),6,13,12;
            (:bool) ^_c (:num) <=_c (:bool) ^_c l [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_EXP_RIGHT),6,13,12,14;
            (:num->bool) <=_c (:bool) ^_c l [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_EXP_UNIV]),6,13,12,15;
            (:real) <=_c (:num->bool) /\
            (:num->bool) <=_c (:bool) ^_c l [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [CARD_EQ_REAL; CARD_EQ_IMP_LE]),6,13,12,16;
            (:real) <=_c (:bool) ^_c l [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num->bool)")),6,13,12,17;
            (:num) <=_c (:real) /\ (:real) <=_c (:bool) ^_c l [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [CARD_LT_NUM_REAL; CARD_LT_IMP_LE]),6,13,12,18;
            (:num) <=_c (:bool) ^_c l [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:real)")),6,13,12,19;
            (:num) <=_c cartesian_product l (\i. (:bool)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARTESIAN_PRODUCT_CONST]),6,13,12,20;
            (!(c :B). !i. i IN k /\ {c} <_c s i ==> (:bool) <=_c s i) [22]
            proof
              let c be B;
              !i. i IN k /\ {c} <_c s i ==> (:bool) <=_c s i [23]
              proof
                let i be K;
                i IN k ==> {c} +_c {T} <=_c s i ==> (:bool) <=_c s i [24]
                proof
                  assume i IN k [25];
                  2 <= 1 + 1 [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),6,13,12,25;
                  (:bool) <=_c {c} +_c {T} [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [CARD_LE_CARD;
  FINITE_BOOL;
  CARD_ADD_FINITE_EQ;
  FINITE_SING;
  CARD_ADD_C;
  CARD_SING;
  CARD_BOOL]),6,13,12,25,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_TRANS)),6,13,12,25,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) ((o) MP_TAC (ISPEC (parse_term "T"))) (MATCH_MP CARD_LT_IMP_SUC_LE)))),6,13,12,24;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),6,13,12,23;
            !i. i IN k /\ ~(?a. s i SUBSET {a}) ==> (:bool) <=_c s i [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_LE_SING; CARD_NOT_LE]),6,13,12,22;
            !i.
                i IN {i | i IN k /\ ~(?a. s i SUBSET {a})}
                ==> (:bool) <=_c s i [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,13,12,28;
            !i. i IN l ==> (\i. (:bool)) i <=_c s i [30]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "l")),6,13,12,29;
            cartesian_product l (\i. (:bool)) <=_c
            cartesian_product l s [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_CARTESIAN_PRODUCT),6,13,12,30;
            (:num) <=_c cartesian_product l (\i. (:bool)) /\
            cartesian_product l (\i. (:bool)) <=_c
            cartesian_product l s [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,13,12,21,31;
            (:num) <=_c cartesian_product l s [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "cartesian_product l (\\i:K. (:bool))")),6,13,12,32;
            (:num) <=_c
            cartesian_product {i | i IN k /\ ~(?a. s i SUBSET {a})} s /\
            cartesian_product {i | i IN k /\ ~(?a. s i SUBSET {a})} s <=_c
            cartesian_product k s [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_CARTESIAN_PRODUCT_SUBINDEX; SUBSET_RESTRICT]),6,13,12,33;
            (:num) <=_c cartesian_product l s /\
            cartesian_product l s <=_c cartesian_product k s [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "l"),6,13,12,34;
            (:num) <=_c cartesian_product k s [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "cartesian_product l (s:K->A->bool)")),6,13,12,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INFINITE_CARD_LE]),6,13,12,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC
  (parse_term "l = {i | i IN k /\\ ~(?a. (s:K->A->bool) i SUBSET {a})}")),6,10,11;
        ~FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
        ==> ~FINITE (cartesian_product k s) [37]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INFINITE]),6,9;
        FINITE (cartesian_product k s)
        ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [38]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),6,37;
        FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "FINITE (cartesian_product k (s:K->A->bool))")),6,8,38;
        !i. i IN k ==> FINITE (s i) [40]
        proof
          let i be K;
          i IN k ==> FINITE (s i) [41]
          proof
            assume i IN k [42];
            !z.
                (!x. ~(x IN k) ==> z x = ARB) /\
                (!i. i IN k ==> z i IN s i)
                ==> (!x.
                         x IN s i
                         ==> (?x'.
                                  x = x' i /\
                                  (!x. ~(x IN k) ==> x' x = ARB) /\
                                  (!i. i IN k ==> x' i IN s i))) [43]
            proof
              let z be K->A;
              (!i. i IN k ==> z i IN s i)
              ==> (!x. ~(x IN k) ==> z x = ARB)
              ==> (!x.
                       x IN s i
                       ==> (?x'.
                                x = x' i /\
                                (!x. ~(x IN k) ==> x' x = ARB) /\
                                (!i. i IN k ==> x' i IN s i))) [44]
              proof
                assume !i. i IN k ==> z i IN s i [45];
                assume !x. ~(x IN k) ==> z x = ARB [46];
                !x.
                    x IN s i
                    ==> (?x'.
                             x = x' i /\
                             (!x. ~(x IN k) ==> x' x = ARB) /\
                             (!i. i IN k ==> x' i IN s i)) [47]
                proof
                  let x be A;
                  x IN s i
                  ==> (?x'.
                           x = x' i /\
                           (!x. ~(x IN k) ==> x' x = ARB) /\
                           (!i. i IN k ==> x' i IN s i)) [48]
                  proof
                    assume x IN s i [49];
                    (!x'.
                         ~(x' IN k)
                         ==> (if x' = i then x else ARB) = ARB) /\
                    (!i'.
                         i' IN k
                         ==> (if i' = i then x else z i') IN s i') [50]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,42,46,45,49;
                    x = (\j. if j = i then x else z j) i /\
                    (!x'.
                         ~(x' IN k)
                         ==> (\j. if j = i then x else z j) x' = ARB) /\
                    (!i'.
                         i' IN k
                         ==> (\j. if j = i then x else z j) i' IN s i') [51]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),8,42,46,45,49,50;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\j. if j = i then x else (z:K->A) j")),8,42,46,45,49,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),8,42,46,45,48;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:A")),8,42,46,45,47;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,42,44;
            !x.
                (!x'. ~(x' IN k) ==> x x' = ARB) /\
                (!i. i IN k ==> x i IN s i)
                ==> (!x.
                         x IN s i
                         ==> (?x'.
                                  x = x' i /\
                                  (!x. ~(x IN k) ==> x' x = ARB) /\
                                  (!i. i IN k ==> x' i IN s i))) [52]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "z:K->A")),8,42,43;
            (?x. x IN cartesian_product k s)
            ==> (!x.
                     x IN s i
                     ==> (?x'. x = x' i /\ x' IN cartesian_product k s)) [53] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [cartesian_product;
  SUBSET;
  IN_ELIM_THM;
  IN_IMAGE;
  EXTENSIONAL;
  LEFT_IMP_EXISTS_THM]),8,42,52;
            !x.
                x IN s i
                ==> (?x'. x = x' i /\ x' IN cartesian_product k s) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),6,8,42,53;
            FINITE (IMAGE (\x. x i) (cartesian_product k s)) /\
            s i SUBSET IMAGE (\x. x i) (cartesian_product k s) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; SUBSET; IN_IMAGE]),6,8,42,54;
            ?t. FINITE t /\ s i SUBSET t [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (\\x:K->A. x i) (cartesian_product k s)")),6,8,42,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,8,42,56;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),6,8,41;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,8,39,40;
      (!i. i IN k ==> FINITE (s i))
      ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
      ==> FINITE (cartesian_product k s) [57]
      proof
        assume !i. i IN k ==> FINITE (s i) [58];
        assume FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [59];
        !l.
            {i | i IN k /\ ~(?a. s i SUBSET {a})} = l
            ==> (!i. i IN k ==> FINITE (s i))
            ==> FINITE l
            ==> FINITE (cartesian_product k s) [60]
        proof
          let l be K->bool;
          assume {i | i IN k /\ ~(?a. s i SUBSET {a})} = l [61];
          assume !i. i IN k ==> FINITE (s i) [62];
          assume FINITE l [63];
          !i. i IN k DIFF l ==> (?a. s i = {a}) [64]
          proof
            let i be K;
            i IN k ==> (?a. s i SUBSET {a}) ==> (?a. s i = {a}) [65]
            proof
              assume i IN k [66];
              ~(?i. i IN k /\ s i = {})
              ==> (?a. s i SUBSET {a})
              ==> (?a. s i = {a}) [67]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),63,62,61,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY]))),6,63,62,61,66,67;
            i IN k DIFF {i | i IN k /\ ~(?a. s i SUBSET {a})}
            ==> (?a. s i = {a}) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_DIFF; IN_ELIM_THM; IMP_CONJ]),6,63,62,61,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "l"),6,63,62,61,68;
          ?a. !i. i IN k DIFF l ==> s i = {a i} [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM]),6,63,62,61,64;
          !a.
              (!i. i IN k DIFF l ==> s i = {a i})
              ==> FINITE (cartesian_product k s) [70]
          proof
            let a be K->A;
            assume !i. i IN k DIFF l ==> s i = {a i} [71];
            !i. i IN l ==> FINITE (s i) [72]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,63,62,61,71;
            FINITE {s i | i IN l} /\ (!i. i IN l ==> FINITE (s i)) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIMPLE_IMAGE; FINITE_IMAGE]),6,63,62,61,71,72;
            FINITE l /\ FINITE (UNIONS {s i | i IN l}) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNIONS; FORALL_IN_GSPEC]),6,63,62,61,71,73;
            FINITE
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l} [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_RESTRICTED_FUNSPACE),6,63,62,61,71,74;
            !f.
                f IN cartesian_product k s
                ==> f IN
                    {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                         {i | ~(f i = (if i IN k then a i else ARB))} SUBSET
                         l} [76]
            proof
              let f be K->A;
              (!x. ~(x IN k) ==> f x = ARB) /\
              (!i. i IN k ==> f i IN s i)
              ==> IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                  {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l [77]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,63,62,61,71;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [cartesian_product; IN_ELIM_THM; EXTENSIONAL]),6,63,62,61,71,77;
            !x.
                x IN cartesian_product k s
                ==> x IN
                    {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                         {i | ~(f i = (if i IN k then a i else ARB))} SUBSET
                         l} [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:K->A")),6,63,62,61,71,76;
            cartesian_product k s SUBSET
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l} [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [SUBSET]),6,63,62,61,71,78;
            FINITE
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l} /\
            cartesian_product k s SUBSET
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l} [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),6,63,62,61,71,75,79;
            ?t. FINITE t /\ cartesian_product k s SUBSET t [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "{f | IMAGE f l SUBSET UNIONS {(s:K->A->bool) i | i IN l} /\\\n             {i | ~(f i = if i IN k then a i else ARB)} SUBSET l}")),6,63,62,61,71,80;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,63,62,61,71,81;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?a. !i. i IN k DIFF l ==> (s:K->A->bool) i = {a i}")
  STRIP_ASSUME_TAC),6,63,62,61,69,70;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term "l = {i | i IN k /\\ ~(?a. (s:K->A->bool) i SUBSET {a})}")),6,59,58,60;
      FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
      (!i. i IN k ==> FINITE (s i))
      ==> FINITE (cartesian_product k s) [82]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,57;
      FINITE (cartesian_product k s) =
      (FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
       (!i. i IN k ==> FINITE (s i))) [83]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,82;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FINITE_EMPTY]),6,83;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "cartesian_product k (s:K->A->bool) = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COUNTABLE_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(s:K->A->bool) k.
        COUNTABLE(cartesian_product k s) <=>
        cartesian_product k s = {} \/
        FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
        (!i. i IN k ==> COUNTABLE(s i))`,
  ("@binding:Library/card.ml:3302:4:COUNTABLE_CARTESIAN_PRODUCT:0", {miz|(!(s :K->A->bool).
 !k.
     COUNTABLE (cartesian_product k s) =
     (cartesian_product k s = {} \/
      FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
      (!i. i IN k ==> COUNTABLE (s i)))) [1]
proof
  !k (s :K->A->bool).
      COUNTABLE (cartesian_product k (s :K->A->bool)) =
      (cartesian_product k (s :K->A->bool) = {} \/
       FINITE {i | i IN k /\ ~(?a. (s :K->A->bool) i SUBSET {a})} /\
       (!i. i IN k ==> COUNTABLE ((s :K->A->bool) i))) [2]
  proof
    let k be K->bool;
    let s be K->A->bool;
    cartesian_product k s = {}
    ==> COUNTABLE (cartesian_product k s) =
    (cartesian_product k s = {} \/
    FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
    (!i. i IN k ==> COUNTABLE (s i))) [3]
    proof
      assume cartesian_product k s = {} [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COUNTABLE_EMPTY]),4;
    ~(cartesian_product k s = {})
    ==> COUNTABLE (cartesian_product k s) =
    (cartesian_product k s = {} \/
    FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
    (!i. i IN k ==> COUNTABLE (s i))) [5]
    proof
      assume ~(cartesian_product k s = {}) [6];
      COUNTABLE (cartesian_product k s)
      ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
          (!i. i IN k ==> COUNTABLE (s i)) [7]
      proof
        assume COUNTABLE (cartesian_product k s) [8];
        INFINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
        ==> ~COUNTABLE (cartesian_product k s) [9]
        proof
          assume INFINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [10];
          !l.
              {i | i IN k /\ ~(?a. s i SUBSET {a})} = l
              ==> INFINITE l
              ==> ~COUNTABLE (cartesian_product k s) [11]
          proof
            let l be K->bool;
            assume {i | i IN k /\ ~(?a. s i SUBSET {a})} = l [12];
            assume INFINITE l [13];
            ~((:bool) = {}) /\ (:num) <=_c l [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM INFINITE_CARD_LE; UNIV_NOT_EMPTY]),6,13,12;
            (:bool) ^_c (:num) <=_c (:bool) ^_c l [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_EXP_RIGHT),6,13,12,14;
            (:num->bool) <=_c (:bool) ^_c l [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_EXP_UNIV]),6,13,12,15;
            (:real) <=_c (:num->bool) /\
            (:num->bool) <=_c (:bool) ^_c l [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [CARD_EQ_REAL; CARD_EQ_IMP_LE]),6,13,12,16;
            (:real) <=_c (:bool) ^_c l [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num->bool)")),6,13,12,17;
            (:num) <_c (:real) /\ (:real) <=_c (:bool) ^_c l [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARD_LT_NUM_REAL]),6,13,12,18;
            (:num) <_c (:bool) ^_c l [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "(:real)")),6,13,12,19;
            (:num) <_c cartesian_product l (\i. (:bool)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CARTESIAN_PRODUCT_CONST]),6,13,12,20;
            (!(c :B). !i. i IN k /\ {c} <_c s i ==> (:bool) <=_c s i) [22]
            proof
              let c be B;
              !i. i IN k /\ {c} <_c s i ==> (:bool) <=_c s i [23]
              proof
                let i be K;
                i IN k ==> {c} +_c {T} <=_c s i ==> (:bool) <=_c s i [24]
                proof
                  assume i IN k [25];
                  2 <= 1 + 1 [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),6,13,12,25;
                  (:bool) <=_c {c} +_c {T} [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [CARD_LE_CARD;
  FINITE_BOOL;
  CARD_ADD_FINITE_EQ;
  FINITE_SING;
  CARD_ADD_C;
  CARD_SING;
  CARD_BOOL]),6,13,12,25,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_TRANS)),6,13,12,25,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) ((o) MP_TAC (ISPEC (parse_term "T"))) (MATCH_MP CARD_LT_IMP_SUC_LE)))),6,13,12,24;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),6,13,12,23;
            !i. i IN k /\ ~(?a. s i SUBSET {a}) ==> (:bool) <=_c s i [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_LE_SING; CARD_NOT_LE]),6,13,12,22;
            !i.
                i IN {i | i IN k /\ ~(?a. s i SUBSET {a})}
                ==> (:bool) <=_c s i [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,13,12,28;
            !i. i IN l ==> (\i. (:bool)) i <=_c s i [30]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "l")),6,13,12,29;
            cartesian_product l (\i. (:bool)) <=_c
            cartesian_product l s [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_CARTESIAN_PRODUCT),6,13,12,30;
            (:num) <_c cartesian_product l (\i. (:bool)) /\
            cartesian_product l (\i. (:bool)) <=_c
            cartesian_product l s [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,13,12,21,31;
            (:num) <_c cartesian_product l s [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "cartesian_product l (\\i:K. (:bool))")),6,13,12,32;
            (:num) <_c
            cartesian_product {i | i IN k /\ ~(?a. s i SUBSET {a})} s /\
            cartesian_product {i | i IN k /\ ~(?a. s i SUBSET {a})} s <=_c
            cartesian_product k s [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_CARTESIAN_PRODUCT_SUBINDEX; SUBSET_RESTRICT]),6,13,12,33;
            (:num) <_c cartesian_product l s /\
            cartesian_product l s <=_c cartesian_product k s [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "l"),6,13,12,34;
            (:num) <_c cartesian_product k s [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "cartesian_product l (s:K->A->bool)")),6,13,12,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COUNTABLE; ge_c; CARD_NOT_LE]),6,13,12,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC
  (parse_term "l = {i | i IN k /\\ ~(?a. (s:K->A->bool) i SUBSET {a})}")),6,10,11;
        ~FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
        ==> ~COUNTABLE (cartesian_product k s) [37]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INFINITE]),6,9;
        COUNTABLE (cartesian_product k s)
        ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [38]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),6,37;
        FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "COUNTABLE(cartesian_product k (s:K->A->bool))")),6,8,38;
        !i. i IN k ==> COUNTABLE (s i) [40]
        proof
          let i be K;
          i IN k ==> COUNTABLE (s i) [41]
          proof
            assume i IN k [42];
            !z.
                (!x. ~(x IN k) ==> z x = ARB) /\
                (!i. i IN k ==> z i IN s i)
                ==> (!x.
                         x IN s i
                         ==> (?x'.
                                  x = x' i /\
                                  (!x. ~(x IN k) ==> x' x = ARB) /\
                                  (!i. i IN k ==> x' i IN s i))) [43]
            proof
              let z be K->A;
              (!i. i IN k ==> z i IN s i)
              ==> (!x. ~(x IN k) ==> z x = ARB)
              ==> (!x.
                       x IN s i
                       ==> (?x'.
                                x = x' i /\
                                (!x. ~(x IN k) ==> x' x = ARB) /\
                                (!i. i IN k ==> x' i IN s i))) [44]
              proof
                assume !i. i IN k ==> z i IN s i [45];
                assume !x. ~(x IN k) ==> z x = ARB [46];
                !x.
                    x IN s i
                    ==> (?x'.
                             x = x' i /\
                             (!x. ~(x IN k) ==> x' x = ARB) /\
                             (!i. i IN k ==> x' i IN s i)) [47]
                proof
                  let x be A;
                  x IN s i
                  ==> (?x'.
                           x = x' i /\
                           (!x. ~(x IN k) ==> x' x = ARB) /\
                           (!i. i IN k ==> x' i IN s i)) [48]
                  proof
                    assume x IN s i [49];
                    (!x'.
                         ~(x' IN k)
                         ==> (if x' = i then x else ARB) = ARB) /\
                    (!i'.
                         i' IN k
                         ==> (if i' = i then x else z i') IN s i') [50]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,42,46,45,49;
                    x = (\j. if j = i then x else z j) i /\
                    (!x'.
                         ~(x' IN k)
                         ==> (\j. if j = i then x else z j) x' = ARB) /\
                    (!i'.
                         i' IN k
                         ==> (\j. if j = i then x else z j) i' IN s i') [51]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),8,42,46,45,49,50;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\j. if j = i then x else (z:K->A) j")),8,42,46,45,49,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),8,42,46,45,48;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:A")),8,42,46,45,47;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,42,44;
            !x.
                (!x'. ~(x' IN k) ==> x x' = ARB) /\
                (!i. i IN k ==> x i IN s i)
                ==> (!x.
                         x IN s i
                         ==> (?x'.
                                  x = x' i /\
                                  (!x. ~(x IN k) ==> x' x = ARB) /\
                                  (!i. i IN k ==> x' i IN s i))) [52]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "z:K->A")),8,42,43;
            (?x. x IN cartesian_product k s)
            ==> (!x.
                     x IN s i
                     ==> (?x'. x = x' i /\ x' IN cartesian_product k s)) [53] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [cartesian_product;
  SUBSET;
  IN_ELIM_THM;
  IN_IMAGE;
  EXTENSIONAL;
  LEFT_IMP_EXISTS_THM]),8,42,52;
            !x.
                x IN s i
                ==> (?x'. x = x' i /\ x' IN cartesian_product k s) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),6,8,42,53;
            COUNTABLE (IMAGE (\x. x i) (cartesian_product k s)) /\
            s i SUBSET IMAGE (\x. x i) (cartesian_product k s) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [COUNTABLE_IMAGE; SUBSET; IN_IMAGE]),6,8,42,54;
            ?t. COUNTABLE t /\ s i SUBSET t [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (\\x:K->A. x i) (cartesian_product k s)")),6,8,42,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),6,8,42,56;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),6,8,41;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,8,39,40;
      (!i. i IN k ==> COUNTABLE (s i))
      ==> FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})}
      ==> COUNTABLE (cartesian_product k s) [57]
      proof
        assume !i. i IN k ==> COUNTABLE (s i) [58];
        assume FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} [59];
        !l.
            {i | i IN k /\ ~(?a. s i SUBSET {a})} = l
            ==> (!i. i IN k ==> COUNTABLE (s i))
            ==> FINITE l
            ==> COUNTABLE (cartesian_product k s) [60]
        proof
          let l be K->bool;
          assume {i | i IN k /\ ~(?a. s i SUBSET {a})} = l [61];
          assume !i. i IN k ==> COUNTABLE (s i) [62];
          assume FINITE l [63];
          !i. i IN k DIFF l ==> (?a. s i = {a}) [64]
          proof
            let i be K;
            i IN k ==> (?a. s i SUBSET {a}) ==> (?a. s i = {a}) [65]
            proof
              assume i IN k [66];
              ~(?i. i IN k /\ s i = {})
              ==> (?a. s i SUBSET {a})
              ==> (?a. s i = {a}) [67]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),63,62,61,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY]))),6,63,62,61,66,67;
            i IN k DIFF {i | i IN k /\ ~(?a. s i SUBSET {a})}
            ==> (?a. s i = {a}) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_DIFF; IN_ELIM_THM; IMP_CONJ]),6,63,62,61,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "l"),6,63,62,61,68;
          ?a. !i. i IN k DIFF l ==> s i = {a i} [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM]),6,63,62,61,64;
          !a.
              (!i. i IN k DIFF l ==> s i = {a i})
              ==> COUNTABLE (cartesian_product k s) [70]
          proof
            let a be K->A;
            assume !i. i IN k DIFF l ==> s i = {a i} [71];
            !x. x IN l ==> COUNTABLE (s x) [72]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,63,62,61,71;
            COUNTABLE {s i | i IN l} /\
            (!s'. s' IN {s i | i IN l} ==> COUNTABLE s') [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SIMPLE_IMAGE; FORALL_IN_IMAGE; FINITE_IMP_COUNTABLE; COUNTABLE_IMAGE]),6,63,62,61,71,72;
            COUNTABLE (UNIONS {s i | i IN l}) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_UNIONS),6,63,62,61,71,73;
            COUNTABLE l /\ COUNTABLE (UNIONS {s i | i IN l}) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMP_COUNTABLE]),6,63,62,61,71,74;
            COUNTABLE
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l /\
                 FINITE {i | ~(f i = (if i IN k then a i else ARB))}} [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_RESTRICTED_FUNSPACE),6,63,62,61,71,75;
            !f.
                f IN cartesian_product k s
                ==> f IN
                    {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                         {i | ~(f i = (if i IN k then a i else ARB))} SUBSET
                         l /\
                         FINITE
                         {i | ~(f i = (if i IN k then a i else ARB))}} [77]
            proof
              let f be K->A;
              (!x. ~(x IN k) ==> f x = ARB) /\
              (!i. i IN k ==> f i IN s i)
              ==> IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                  {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l [78]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,63,62,61,71;
              (!x. ~(x IN k) ==> f x = ARB) /\
              (!i. i IN k ==> f i IN s i)
              ==> IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                  {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l /\
                  FINITE {i | ~(f i = (if i IN k then a i else ARB))} [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [MESON [FINITE_SUBSET]
     (parse_term "FINITE t ==> (s SUBSET t /\\ FINITE s <=> s SUBSET t)")]),6,63,62,61,71,78;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [cartesian_product; IN_ELIM_THM; EXTENSIONAL]),6,63,62,61,71,79;
            !x.
                x IN cartesian_product k s
                ==> x IN
                    {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                         {i | ~(f i = (if i IN k then a i else ARB))} SUBSET
                         l /\
                         FINITE
                         {i | ~(f i = (if i IN k then a i else ARB))}} [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:K->A")),6,63,62,61,71,77;
            cartesian_product k s SUBSET
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l /\
                 FINITE {i | ~(f i = (if i IN k then a i else ARB))}} [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [SUBSET]),6,63,62,61,71,80;
            COUNTABLE
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l /\
                 FINITE {i | ~(f i = (if i IN k then a i else ARB))}} /\
            cartesian_product k s SUBSET
            {f | IMAGE f l SUBSET UNIONS {s i | i IN l} /\
                 {i | ~(f i = (if i IN k then a i else ARB))} SUBSET l /\
                 FINITE {i | ~(f i = (if i IN k then a i else ARB))}} [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),6,63,62,61,71,76,81;
            ?t. COUNTABLE t /\ cartesian_product k s SUBSET t [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "{f | IMAGE f l SUBSET UNIONS {(s:K->A->bool) i | i IN l} /\\\n             {i | ~(f i = if i IN k then a i else ARB)} SUBSET l /\\\n             FINITE {i | ~(f i = if i IN k then a i else ARB)}}")),6,63,62,61,71,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),6,63,62,61,71,83;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?a. !i. i IN k DIFF l ==> (s:K->A->bool) i = {a i}")
  STRIP_ASSUME_TAC),6,63,62,61,69,70;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term "l = {i | i IN k /\\ ~(?a. (s:K->A->bool) i SUBSET {a})}")),6,59,58,60;
      FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
      (!i. i IN k ==> COUNTABLE (s i))
      ==> COUNTABLE (cartesian_product k s) [84]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,57;
      COUNTABLE (cartesian_product k s) =
      (FINITE {i | i IN k /\ ~(?a. s i SUBSET {a})} /\
       (!i. i IN k ==> COUNTABLE (s i))) [85]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,84;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COUNTABLE_EMPTY]),6,85;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "cartesian_product k (s:K->A->bool) = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_EXP_FINITE_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
        FINITE(s ^_c t) <=>
        (?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t`,
  ("@binding:Library/card.ml:3378:4:CARD_EXP_FINITE_EQ:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  FINITE (s ^_c t) =
  ((?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t))) [1]
proof
  let s be A->bool;
  let t be B->bool;
  t = {}
  ==> ((?i. i IN t /\ s = {}) \/
       FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\
       (!i. i IN t ==> FINITE s)) =
      ((?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t) [2]
  proof
    assume t = {} [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; EMPTY_GSPEC; FINITE_EMPTY]),3;
  ~(t = {})
  ==> ((?i. i IN t /\ s = {}) \/
       FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\
       (!i. i IN t ==> FINITE s)) =
      ((?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t) [4]
  proof
    assume ~(t = {}) [5];
    (?a. s SUBSET {a})
    ==> ((?i. i IN t /\ s = {}) \/
    FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\ (!i. i IN t ==> FINITE s)) =
    ((?a. s SUBSET {a}) \/ FINITE s /\ FINITE t) [6]
    proof
      assume ?a. s SUBSET {a} [7];
      s = {} \/ FINITE s [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_SUBSET; FINITE_SING; EMPTY_SUBSET]),5,7;
      ~(!i. i IN t ==> ~(s = {})) \/ (!i. i IN t ==> FINITE s) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(t = {}) ==> ((!a. a IN t ==> P) <=> P)")]),5,7,8;
      (?i. i IN t /\ s = {}) \/ (!i. i IN t ==> FINITE s) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [MESON [] (parse_term "(?x. P x /\\ Q x) <=> ~(!x. P x ==> ~Q x)")]),5,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY; IN_GSPEC]),5,7,10;
    ~(?a. s SUBSET {a})
    ==> ((?i. i IN t /\ s = {}) \/
    FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\ (!i. i IN t ==> FINITE s)) =
    ((?a. s SUBSET {a}) \/ FINITE s /\ FINITE t) [11]
    proof
      assume ~(?a. s SUBSET {a}) [12];
      (s = {} \/ FINITE t /\ FINITE s) = (FINITE s /\ FINITE t) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_SUBSET; FINITE_SING; EMPTY_SUBSET]),5,12;
      (~(!i. i IN t ==> ~(s = {})) \/
       FINITE t /\ (!i. i IN t ==> FINITE s)) =
      (FINITE s /\ FINITE t) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(t = {}) ==> ((!a. a IN t ==> P) <=> P)")]),5,12,13;
      ((?i. i IN t /\ s = {}) \/ FINITE t /\ (!i. i IN t ==> FINITE s)) =
      (FINITE s /\ FINITE t) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [MESON [] (parse_term "(?x. P x /\\ Q x) <=> ~(!x. P x ==> ~Q x)")]),5,12,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY; IN_GSPEC]),5,12,15;
    ((?i. i IN t /\ s = {}) \/
    FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\ (!i. i IN t ==> FINITE s)) =
    ((?a. s SUBSET {a}) \/ FINITE s /\ FINITE t) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?a:A. s SUBSET {a}")),5,6,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; EMPTY_GSPEC; FINITE_EMPTY]),5,16;
  ((?i. i IN t /\ s = {}) \/
   FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\
   (!i. i IN t ==> FINITE s)) =
  ((?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t) [17]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "t:B->bool = {}")),2,4;
  (cartesian_product t (\i. s) = {} \/
   FINITE {i | i IN t /\ ~(?a. s SUBSET {a})} /\
   (!i. i IN t ==> FINITE s)) =
  ((?a. s SUBSET {a}) \/ t = {} \/ FINITE s /\ FINITE t) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARTESIAN_PRODUCT_EQ_EMPTY]),17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CARTESIAN_PRODUCT_CONST; FINITE_CARTESIAN_PRODUCT]),18;
|miz}));;

let CARD_EQ_CARTESIAN_PRODUCT_DISJOINT_UNION = Miz3_inline.prove
 (`!(f:K->A->bool) k l.
        DISJOINT k l
        ==> cartesian_product (k UNION l) f =_c
            cartesian_product k f CROSS cartesian_product l f`,
  ("@binding:Library/card.ml:3393:4:CARD_EQ_CARTESIAN_PRODUCT_DISJOINT_UNION:0", {miz|!(f:K->A->bool) k l. (DISJOINT k l
==> cartesian_product (k UNION l) f =_c
    cartesian_product k f CROSS cartesian_product l f)
proof
  let f be K->A->bool;
  let k l be K->bool;
  assume DISJOINT k l [hyp];
  exists f' g.
      (forall x.
           x IN cartesian_product (k UNION l) f
           ==> f' x IN cartesian_product k f CROSS cartesian_product l f /\
               g (f' x) = x) /\
      (forall y.
           y IN cartesian_product k f CROSS cartesian_product l f
           ==> g y IN cartesian_product (k UNION l) f /\ f' (g y) = y) [sufficient]
  proof
    take (\(f :K->A). RESTRICTION k f,RESTRICTION l f);
    (forall x.
         (forall x'. ~(x' IN k UNION l) ==> x x' = ARB) /\
         (forall i. i IN k ==> x i IN f i) /\
         (forall i. i IN l ==> x i IN f i)
         ==> (\x'.
                  if x' IN k
                  then RESTRICTION k x x'
                  else RESTRICTION l x x') =
             x) /\
    (forall p1 p2.
         ((forall x. ~(x IN k) ==> p1 x = ARB) /\
          (forall i. i IN k ==> p1 i IN f i)) /\
         (forall x. ~(x IN l) ==> p2 x = ARB) /\
         (forall i. i IN l ==> p2 i IN f i)
         ==> ((forall x.
                   ~(x IN k UNION l)
                   ==> (if x IN k then p1 x else p2 x) = ARB) /\
              (forall i. i IN l ==> (if i IN k then p1 i else p2 i) IN f i)) /\
             (forall x. x IN l ==> (if x IN k then p1 x else p2 x) = p2 x)) [sufficient7] by (REWRITE_TAC [FUN_EQ_THM; RESTRICTION] THEN ASM SET_TAC []), hyp;
    (forall x.
         EXTENSIONAL (k UNION l) x /\
         (forall i. i IN k ==> x i IN f i) /\
         (forall i. i IN l ==> x i IN f i)
         ==> (\x'.
                  if x' IN k
                  then RESTRICTION k x x'
                  else RESTRICTION l x x') =
             x) /\
    (forall p1 p2.
         (EXTENSIONAL k p1 /\ (forall i. i IN k ==> p1 i IN f i)) /\
         EXTENSIONAL l p2 /\
         (forall i. i IN l ==> p2 i IN f i)
         ==> (EXTENSIONAL (k UNION l) (\x. if x IN k then p1 x else p2 x) /\
              (forall i. i IN l ==> (if i IN k then p1 i else p2 i) IN f i)) /\
             (forall x. x IN l ==> (if x IN k then p1 x else p2 x) = p2 x)) [sufficient6] by REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM], sufficient7;
    (forall x.
         EXTENSIONAL (k UNION l) x /\
         (forall i. i IN k UNION l ==> x i IN f i)
         ==> ((forall i. i IN k ==> x i IN f i) /\
              (forall i. i IN l ==> x i IN f i)) /\
             (\x'.
                  if x' IN k
                  then RESTRICTION k x x'
                  else RESTRICTION l x x') =
             x) /\
    (forall p1 p2.
         (EXTENSIONAL k p1 /\ (forall i. i IN k ==> p1 i IN f i)) /\
         EXTENSIONAL l p2 /\
         (forall i. i IN l ==> p2 i IN f i)
         ==> (EXTENSIONAL (k UNION l) (\x. if x IN k then p1 x else p2 x) /\
              (forall i.
                   i IN k UNION l
                   ==> (if i IN k then p1 i else p2 i) IN f i)) /\
             (EXTENSIONAL k p1 /\
              (forall x. x IN k ==> (if x IN k then p1 x else p2 x) = p1 x)) /\
             EXTENSIONAL l p2 /\
             (forall x. x IN l ==> (if x IN k then p1 x else p2 x) = p2 x)) [sufficient5] by SIMP_TAC [FORALL_IN_UNION], hyp, sufficient6;
    (forall x.
         x IN cartesian_product (k UNION l) f
         ==> ((forall i. i IN k ==> x i IN f i) /\
              (forall i. i IN l ==> x i IN f i)) /\
             (\x'.
                  if x' IN k
                  then RESTRICTION k x x'
                  else RESTRICTION l x x') =
             x) /\
    (forall p1 p2.
         p1 IN cartesian_product k f /\ p2 IN cartesian_product l f
         ==> (\x. if x IN k then p1 x else p2 x) IN
             cartesian_product (k UNION l) f /\
             RESTRICTION k (\x. if x IN k then p1 x else p2 x) = p1 /\
             RESTRICTION l (\x. if x IN k then p1 x else p2 x) = p2) [sufficient4] by REWRITE_TAC [RESTRICTION_UNIQUE; IN_CARTESIAN_PRODUCT], sufficient5;
    (forall x.
         x IN cartesian_product (k UNION l) f
         ==> (RESTRICTION k x IN cartesian_product k f /\
              RESTRICTION l x IN cartesian_product l f) /\
             (\x'.
                  if x' IN k
                  then RESTRICTION k x x'
                  else RESTRICTION l x x') =
             x) /\
    (forall p1 p2.
         p1 IN cartesian_product k f /\ p2 IN cartesian_product l f
         ==> (\x. if x IN k then p1 x else p2 x) IN
             cartesian_product (k UNION l) f /\
             RESTRICTION k (\x. if x IN k then p1 x else p2 x) = p1 /\
             RESTRICTION l (\x. if x IN k then p1 x else p2 x) = p2) [sufficient3] by REWRITE_TAC [RESTRICTION_IN_CARTESIAN_PRODUCT], sufficient4;
    (forall x.
         x IN cartesian_product (k UNION l) f
         ==> (\f. RESTRICTION k f,RESTRICTION l f) x IN
             cartesian_product k f CROSS cartesian_product l f /\
             (\(f',g) x. if x IN k then f' x else g x)
             ((\f. RESTRICTION k f,RESTRICTION l f) x) =
             x) /\
    (forall y.
         y IN cartesian_product k f CROSS cartesian_product l f
         ==> (\(f',g) x. if x IN k then f' x else g x) y IN
             cartesian_product (k UNION l) f /\
             (\f. RESTRICTION k f,RESTRICTION l f)
             ((\(f',g) x. if x IN k then f' x else g x) y) =
             y) [sufficient2] by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; PAIR_EQ], sufficient3;
  qed by EXISTS_TAC `\((f:K->A),g) x. if x IN k then f x else g x`, hyp, sufficient2;
qed by REWRITE_TAC [EQ_C_BIJECTIONS], sufficient;
|miz}));;

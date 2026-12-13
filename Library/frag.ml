(* ========================================================================= *)
(* A formulation of free Abelian groups on :A using a type :(A)frag.         *)
(* ========================================================================= *)

let frag_tybij =
  let th = Miz3_inline.prove
   (`?f:A->int. FINITE {x | ~(f x = &0)}`,
    ("@binding:Library/frag.ml:6:11:__miz3_local_269:0", {miz|(?(f :A->int). FINITE {x | ~(f x = &0)})
proof
  take \(x :A). (&0 :int);
qed by REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY];
|miz})) in
  new_type_definition "frag" ("mk_frag","dest_frag") th;;

let frag_support = new_definition
 `frag_support (x:A frag) = {a | ~(dest_frag x a = &0)}`;;

let frag_0 = new_definition
 `frag_0:A frag = mk_frag (\x. &0)`;;

let frag_of = new_definition
 `frag_of (c:A) = mk_frag (\a. if a = c then &1 else &0)`;;

let frag_neg = new_definition
 `frag_neg (x:A frag) = mk_frag (\a. --(dest_frag x a))`;;

let frag_cmul = new_definition
 `frag_cmul c (x:A frag) = mk_frag (\a. c * dest_frag x a)`;;

let frag_add = new_definition
 `frag_add (x:A frag) y = mk_frag (\a. dest_frag x a + dest_frag y a)`;;

let frag_sub = new_definition
 `frag_sub (x:A frag) y = mk_frag (\a. dest_frag x a - dest_frag y a)`;;

let FRAG_EQ = Miz3_inline.prove
 (`!c1 c2:A frag. c1 = c2 <=> dest_frag c1 = dest_frag c2`,
  ("@binding:Library/frag.ml:33:4:FRAG_EQ:0", {miz|!(c1:(A)frag) c2. (c1 = c2 <=> dest_frag c1 = dest_frag c2) by MESON_TAC [frag_tybij];
|miz}));;

let DEST_FRAG_0 = Miz3_inline.prove
 (`dest_frag(frag_0:A frag) = \x. &0`,
  ("@binding:Library/frag.ml:37:4:DEST_FRAG_0:0", {miz|dest_frag (frag_0 :(A)frag) = (\x. &0) by REWRITE_TAC [frag_0; GSYM (CONJUNCT2 frag_tybij); EMPTY_GSPEC; FINITE_EMPTY];
|miz}));;

let DEST_FRAG_OF = Miz3_inline.prove
 (`!c:A. dest_frag(frag_of c) = \a. if a = c then &1 else &0`,
  ("@binding:Library/frag.ml:42:4:DEST_FRAG_OF:0", {miz|!(c:A). (dest_frag (frag_of c) = (\a. if a = c then &1 else &0))
proof
  forall c. FINITE {(x :A) | ~(if (x :A) = c then false else true)} [sufficient4] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`; SING_GSPEC; FINITE_SING];
  forall c.
      FINITE
      {(x :A) | ~(if (x :A) = c
                  then &1 = (&0 :int)
                  else (&0 :int) = (&0 :int))} [sufficient3] by CONV_TAC INT_REDUCE_CONV, sufficient4;
  forall c.
      FINITE
      {(x :A) | ~(if (x :A) = c then (=) (&1 :int) else (=) (&0)) (&0)} [sufficient2] by ONCE_REWRITE_TAC [COND_RATOR], sufficient3;
  forall c.
      FINITE {(x :A) | ~((if (x :A) = c then (&1 :int) else &0) = &0)} [sufficient] by ONCE_REWRITE_TAC [COND_RAND], sufficient2;
qed by REWRITE_TAC [frag_of; GSYM (CONJUNCT2 frag_tybij)], sufficient;
|miz}));;

let DEST_FRAG_NEG = Miz3_inline.prove
 (`!x:A frag. dest_frag(frag_neg x) = \a. --(dest_frag x a)`,
  ("@binding:Library/frag.ml:50:4:DEST_FRAG_NEG:0", {miz|!(x:(A)frag). (dest_frag (frag_neg x) = (\a. --dest_frag x a))
proof
  (!(x :(A)frag). FINITE {x' | ~(--dest_frag x x' = &0)}) [sufficient] by (REWRITE_TAC [INT_NEG_EQ_0] THEN REWRITE_TAC [frag_tybij; ETA_AX]);
qed by REWRITE_TAC [frag_neg; GSYM (CONJUNCT2 frag_tybij)], sufficient;
|miz}));;

let DEST_FRAG_CMUL = Miz3_inline.prove
 (`!c x:A frag. dest_frag(frag_cmul c x) = \a. c * dest_frag x a`,
  ("@binding:Library/frag.ml:55:4:DEST_FRAG_CMUL:0", {miz|!c (x:(A)frag). (dest_frag (frag_cmul c x) = (\a. c * dest_frag x a))
proof
  let c be int;
  let x be (A)frag;
  exists t. FINITE t /\ {x' | ~(c * dest_frag x x' = &0)} SUBSET t [sufficient2]
  proof
    take {a | ~(dest_frag x a = &0)};
    FINITE {a | ~(dest_frag x a = &0)} [sufficient3] by REWRITE_TAC [frag_tybij; ETA_AX];
  qed by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; INT_MUL_RZERO], sufficient3;
  FINITE {x' | ~(c * dest_frag x x' = &0)} [sufficient] by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
qed by REWRITE_TAC [frag_cmul; GSYM (CONJUNCT2 frag_tybij)], sufficient;
|miz}));;

let DEST_FRAG_ADD = Miz3_inline.prove
 (`!x y:A frag. dest_frag(frag_add x y) = \a. dest_frag x a + dest_frag y a`,
  ("@binding:Library/frag.ml:63:4:DEST_FRAG_ADD:0", {miz|!(x:(A)frag) y. (dest_frag (frag_add x y) = (\a. dest_frag x a + dest_frag y a))
proof
  let x y be (A)frag;
  exists t.
      FINITE t /\ {x' | ~(dest_frag x x' + dest_frag y x' = &0)} SUBSET t [sufficient2]
  proof
    take {a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)};
    FINITE ({a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}) /\
    (forall x'.
         ~(dest_frag x x' + dest_frag y x' = &0)
         ==> ~(dest_frag x x' = &0) \/ ~(dest_frag y x' = &0)) [sufficient3] by (SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_ADD_LID] THEN REWRITE_TAC [FINITE_UNION; frag_tybij; ETA_AX]);
  qed by SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION], sufficient3;
  FINITE {x' | ~(dest_frag x x' + dest_frag y x' = &0)} [sufficient] by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
qed by REWRITE_TAC [frag_add; GSYM (CONJUNCT2 frag_tybij)], sufficient;
|miz}));;

let DEST_FRAG_SUB = Miz3_inline.prove
 (`!x y:A frag. dest_frag(frag_sub x y) = \a. dest_frag x a - dest_frag y a`,
  ("@binding:Library/frag.ml:72:4:DEST_FRAG_SUB:0", {miz|!(x:(A)frag) y. (dest_frag (frag_sub x y) = (\a. dest_frag x a - dest_frag y a))
proof
  let x y be (A)frag;
  exists t.
      FINITE t /\ {x' | ~(dest_frag x x' - dest_frag y x' = &0)} SUBSET t [sufficient2]
  proof
    take {a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)};
    FINITE ({a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}) /\
    (forall x'.
         ~(dest_frag x x' - dest_frag y x' = &0)
         ==> ~(dest_frag x x' = &0) \/ ~(dest_frag y x' = &0)) [sufficient3] by (SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_SUB_RZERO] THEN REWRITE_TAC [FINITE_UNION; frag_tybij; ETA_AX]);
  qed by SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION], sufficient3;
  FINITE {x' | ~(dest_frag x x' - dest_frag y x' = &0)} [sufficient] by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
qed by REWRITE_TAC [frag_sub; GSYM (CONJUNCT2 frag_tybij)], sufficient;
|miz}));;

let FRAG_OF_NONZERO = Miz3_inline.prove
 (`!a:A. ~(frag_of a = frag_0)`,
  ("@binding:Library/frag.ml:81:4:FRAG_OF_NONZERO:0", {miz|!(a:A). (~(frag_of a = frag_0))
proof
  let a be A;
  ~((&1 :int) = &0) [sufficient2] by CONV_TAC INT_REDUCE_CONV;
  dest_frag (frag_of a) a = dest_frag frag_0 a ==> false [sufficient] by REWRITE_TAC [DEST_FRAG_OF; DEST_FRAG_0], sufficient2;
qed by DISCH_THEN
  ((o) ((o) MP_TAC (SPEC `a:A`))
     (MATCH_MP
        (MESON []
           `c = d ==> !a:A. dest_frag c a = dest_frag d a`))), sufficient;
|miz}));;

let FRAG_MODULE =
  let tac =
    REPEAT(CONJ_TAC ORELSE GEN_TAC) THEN
   GEN_REWRITE_TAC ONCE_DEPTH_CONV
    [MESON[CONJUNCT1 frag_tybij; FUN_EQ_THM]
      `!x y:A frag. x = y <=> !a. dest_frag x a = dest_frag y a`] THEN
   GEN_REWRITE_TAC TOP_DEPTH_CONV
     [DEST_FRAG_0; DEST_FRAG_NEG; DEST_FRAG_CMUL;
      DEST_FRAG_ADD; DEST_FRAG_SUB; BETA_THM] THEN
   GEN_REWRITE_TAC DEPTH_CONV
    [AND_FORALL_THM; LEFT_OR_FORALL_THM; RIGHT_OR_FORALL_THM] THEN
   ((MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) ORELSE
    TRY(AP_TERM_TAC THEN ABS_TAC)) THEN
   CONV_TAC INT_RING in
  fun tm -> prove(tm,tac);;

let FINITE_FRAG_SUPPORT = Miz3_inline.prove
 (`!x:A frag. FINITE(frag_support (x:A frag))`,
  ("@binding:Library/frag.ml:104:4:FINITE_FRAG_SUPPORT:0", {miz|!(x:(A)frag). (FINITE (frag_support x)) by REWRITE_TAC [frag_support; frag_tybij; ETA_AX];
|miz}));;

let FRAG_SUPPORT_0 = Miz3_inline.prove
 (`frag_support frag_0 = {}`,
  ("@binding:Library/frag.ml:108:4:FRAG_SUPPORT_0:0", {miz|frag_support (frag_0 :(?143441)frag) = {} by REWRITE_TAC [frag_support; DEST_FRAG_0; EMPTY_GSPEC];
|miz}));;

let FRAG_SUPPORT_OF = Miz3_inline.prove
 (`!a:A. frag_support(frag_of a) = {a}`,
  ("@binding:Library/frag.ml:112:4:FRAG_SUPPORT_OF:0", {miz|!(a:A). (frag_support (frag_of a) = {a})
proof
  forall a. {(a' :A) | ~(if (a' :A) = a then false else true)} = {a} [sufficient4] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`; SING_GSPEC];
  forall a.
      {(a' :A) | ~(if (a' :A) = a
                   then &1 = (&0 :int)
                   else (&0 :int) = (&0 :int))} =
      {a} [sufficient3] by CONV_TAC INT_REDUCE_CONV, sufficient4;
  forall a.
      {(a' :A) | ~(if (a' :A) = a then (=) (&1 :int) else (=) (&0)) (&0)} =
      {a} [sufficient2] by ONCE_REWRITE_TAC [COND_RATOR], sufficient3;
  forall a.
      {(a' :A) | ~((if (a' :A) = a then (&1 :int) else &0) = &0)} = {a} [sufficient] by ONCE_REWRITE_TAC [COND_RAND], sufficient2;
qed by REWRITE_TAC [frag_support; DEST_FRAG_OF], sufficient;
|miz}));;

let FRAG_SUPPORT_NEG = Miz3_inline.prove
 (`!x:A frag. frag_support(frag_neg x) = frag_support x`,
  ("@binding:Library/frag.ml:120:4:FRAG_SUPPORT_NEG:0", {miz|!(x:(A)frag). (frag_support (frag_neg x) = frag_support x) by REWRITE_TAC [frag_support; DEST_FRAG_NEG; INT_NEG_EQ_0];
|miz}));;

let FRAG_SUPPORT_CMUL = Miz3_inline.prove
 (`!a x:A frag. frag_support(frag_cmul a x) SUBSET frag_support x`,
  ("@binding:Library/frag.ml:124:4:FRAG_SUPPORT_CMUL:0", {miz|!a (x:(A)frag). (frag_support (frag_cmul a x) SUBSET frag_support x) by (REWRITE_TAC [frag_support; DEST_FRAG_CMUL] THEN SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; INT_MUL_RZERO]);
|miz}));;

let FRAG_SUPPORT_ADD = Miz3_inline.prove
 (`!x y:A frag. frag_support(frag_add x y) SUBSET
                frag_support x UNION frag_support y`,
  ("@binding:Library/frag.ml:130:4:FRAG_SUPPORT_ADD:0", {miz|!(x:(A)frag) y. (frag_support (frag_add x y) SUBSET frag_support x UNION frag_support y)
proof
  (!(x :(A)frag).
   forall y.
       {a | ~(dest_frag x a + dest_frag y a = &0)} SUBSET
       {a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}) [sufficient] by SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION; GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_ADD_LID];
qed by REWRITE_TAC [frag_support; DEST_FRAG_ADD], sufficient;
|miz}));;

let FRAG_SUPPORT_SUB = Miz3_inline.prove
 (`!x y:A frag. frag_support(frag_sub x y) SUBSET
                frag_support x UNION frag_support y`,
  ("@binding:Library/frag.ml:137:4:FRAG_SUPPORT_SUB:0", {miz|!(x:(A)frag) y. (frag_support (frag_sub x y) SUBSET frag_support x UNION frag_support y)
proof
  (!(x :(A)frag).
   forall y.
       {a | ~(dest_frag x a - dest_frag y a = &0)} SUBSET
       {a | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}) [sufficient] by SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION; GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_SUB_RZERO];
qed by REWRITE_TAC [frag_support; DEST_FRAG_SUB], sufficient;
|miz}));;

let FRAG_SUPPORT_EQ_EMPTY = Miz3_inline.prove
 (`!c:A frag. frag_support c = {} <=> c = frag_0`,
  ("@binding:Library/frag.ml:144:4:FRAG_SUPPORT_EQ_EMPTY:0", {miz|!(c:(A)frag). (frag_support c = {} <=> c = frag_0)
proof
  forall c. (!(x :A). ~(x IN frag_support c)) <=> c = frag_0 [sufficient] by REWRITE_TAC [MESON [frag_tybij] `c = d <=> dest_frag c = dest_frag d`; DEST_FRAG_0; FUN_EQ_THM; frag_support; IN_ELIM_THM];
qed by REWRITE_TAC [EXTENSION; NOT_IN_EMPTY], sufficient;
|miz}));;

let FRAG_OF_EQ = Miz3_inline.prove
 (`!x y:A. frag_of x = frag_of y <=> x = y`,
  ("@binding:Library/frag.ml:150:4:FRAG_OF_EQ:0", {miz|!(x:A) y. (frag_of x = frag_of y <=> x = y) by MESON_TAC [FRAG_SUPPORT_OF; SET_RULE `{x} = {y} <=> x = y`];
|miz}));;

let FRAG_ADD_EQ_0 = Miz3_inline.prove
 (`!c1 c2:A frag.
        DISJOINT (frag_support c1) (frag_support c2) /\
        frag_add c1 c2 = frag_0
        ==> c1 = frag_0 /\ c2 = frag_0`,
  ("@binding:Library/frag.ml:154:4:FRAG_ADD_EQ_0:0", {miz|!(c1:(A)frag) c2. (DISJOINT (frag_support c1) (frag_support c2) /\ frag_add c1 c2 = frag_0
==> c1 = frag_0 /\ c2 = frag_0)
proof
  let c1 c2 be (A)frag;
  now [sufficient2]
    assume DISJOINT {a | ~(dest_frag c1 a = &0)} {a | ~(dest_frag c2 a = &0)} [hyp];
    thus dest_frag (frag_add c1 c2) = dest_frag frag_0
    ==> dest_frag c1 = dest_frag frag_0 /\ dest_frag c2 = dest_frag frag_0
    proof
      forall x.
          dest_frag c1 x + dest_frag c2 x = &0
          ==> dest_frag c1 x = &0 /\ dest_frag c2 x = &0 [sufficient4]
      proof
        let x be A;
        ~(~(dest_frag c1 x = &0) /\ ~(dest_frag c2 x = &0)) [sufficient5] by ASM SET_TAC [], hyp;
      qed by MATCH_MP_TAC
        (INT_ARITH
           `~(~(x:int = &0) /\ ~(y = &0)) ==> x + y = &0 ==> x = &0 /\ y = &0`), sufficient5;
      (forall x. dest_frag c1 x + dest_frag c2 x = &0)
      ==> (forall x. dest_frag c1 x = &0 /\ dest_frag c2 x = &0) [sufficient3] by MATCH_MP_TAC MONO_FORALL, sufficient4;
    qed by REWRITE_TAC [DEST_FRAG_ADD; DEST_FRAG_0; FUN_EQ_THM; AND_FORALL_THM], sufficient3;
  end;
  DISJOINT {a | ~(dest_frag c1 a = &0)} {a | ~(dest_frag c2 a = &0)} /\
  dest_frag (frag_add c1 c2) = dest_frag frag_0
  ==> dest_frag c1 = dest_frag frag_0 /\ dest_frag c2 = dest_frag frag_0 [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [frag_support; FRAG_EQ], sufficient;
|miz}));;

let NEUTRAL_FRAG_ADD = Miz3_inline.prove
 (`neutral frag_add :A frag = frag_0`,
  ("@binding:Library/frag.ml:166:4:NEUTRAL_FRAG_ADD:0", {miz|neutral frag_add = (frag_0 :(A)frag) by REWRITE_TAC
  [neutral;
  FRAG_MODULE
    `(frag_add x y = y <=> x = frag_0) /\
    (frag_add y x = y <=> x = frag_0)`];
|miz}));;

let MONOIDAL_FRAG_ADD = Miz3_inline.prove
 (`monoidal frag_add`,
  ("@binding:Library/frag.ml:172:4:MONOIDAL_FRAG_ADD:0", {miz|(monoidal :((?143730)frag->(?143730)frag->(?143730)frag)->bool)
frag_add by (REWRITE_TAC [monoidal; NEUTRAL_FRAG_ADD] THEN CONV_TAC FRAG_MODULE);
|miz}));;

let FRAG_CMUL_SUM = Miz3_inline.prove
 (`!f:B->A frag k a.
        frag_cmul a (iterate frag_add k f) =
        iterate frag_add k (\b. frag_cmul a (f b))`,
  ("@binding:Library/frag.ml:176:4:FRAG_CMUL_SUM:0", {miz|(!(f :B->(A)frag).
 !k a.
     frag_cmul a (iterate frag_add k f) =
     iterate frag_add k (\b. frag_cmul a (f b))) [1]
proof
  !k a (f :B->(A)frag).
      frag_cmul a (iterate frag_add k (f :B->(A)frag)) =
      iterate frag_add k (\b. frag_cmul a ((f :B->(A)frag) b)) [2]
  proof
    let k be B->bool;
    let a be int;
    let f be B->(A)frag;
    a = (int_of_num 0)
    ==> frag_cmul a (iterate frag_add k f) =
    iterate frag_add k (\b. frag_cmul a (f b)) [3]
    proof
      assume a = (int_of_num 0) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [INT_MUL_LZERO;
  FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0");
  REWRITE_RULE [NEUTRAL_FRAG_ADD]
    (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD)]),4;
    ~(a = (int_of_num 0))
    ==> frag_cmul a (iterate frag_add k f) =
    iterate frag_add k (\b. frag_cmul a (f b)) [5]
    proof
      assume ~(a = (int_of_num 0)) [6];
      FINITE {x | x IN k /\ ~(f x = frag_0)}
      ==> frag_cmul a
          (iterate frag_add {x | x IN k /\ ~(f x = frag_0)} f) =
          (if T
           then iterate frag_add {x | x IN k /\ ~(f x = frag_0)}
                (\b. frag_cmul a (f b))
           else frag_0) [7]
      proof
        assume FINITE {x | x IN k /\ ~(f x = frag_0)} [8];
        !x k.
            frag_cmul a (iterate frag_add k f) =
            iterate frag_add k (\b. frag_cmul a (f b)) /\
            ~(x IN k) /\
            FINITE k
            ==> frag_cmul a (frag_add (f x) (iterate frag_add k f)) =
                frag_add (frag_cmul a (f x))
                (iterate frag_add k (\b. frag_cmul a (f b))) [9]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [FRAG_MODULE
     (parse_term
        "frag_cmul a (frag_add x y) =\n    frag_add (frag_cmul a x) (frag_cmul a y)")]),6;
        frag_cmul a (neutral frag_add :(A)frag) =
        (neutral frag_add :(A)frag) /\
        (!x k.
             frag_cmul a (iterate frag_add k f) =
             iterate frag_add k (\b. frag_cmul a (f b)) /\
             ~(x IN k) /\
             FINITE k
             ==> frag_cmul a (frag_add (f x) (iterate frag_add k f)) =
                 frag_add (frag_cmul a (f x))
                 (iterate frag_add k (\b. frag_cmul a (f b)))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [NEUTRAL_FRAG_ADD; FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,9;
        frag_cmul a (iterate frag_add {} f) =
        iterate frag_add {} (\b. frag_cmul a (f b)) /\
        (!x k.
             frag_cmul a (iterate frag_add k f) =
             iterate frag_add k (\b. frag_cmul a (f b)) /\
             ~(x IN k) /\
             FINITE k
             ==> frag_cmul a (iterate frag_add (x INSERT k) f) =
                 iterate frag_add (x INSERT k) (\b. frag_cmul a (f b))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),6,10;
        !k.
            FINITE k
            ==> frag_cmul a (iterate frag_add k f) =
                iterate frag_add k (\b. frag_cmul a (f b)) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,11;
        FINITE {x | x IN k /\ ~(f x = frag_0)}
        ==> frag_cmul a
            (iterate frag_add {x | x IN k /\ ~(f x = frag_0)} f) =
            iterate frag_add {x | x IN k /\ ~(f x = frag_0)}
            (\b. frag_cmul a (f b)) [13] by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC
  ((parse_term "{x | x IN k /\\ ~((f:B->A frag) x = frag_0)}"),
    (parse_term "k:B->bool"))),6,12;
        frag_cmul a
        (iterate frag_add {x | x IN k /\ ~(f x = frag_0)} f) =
        iterate frag_add {x | x IN k /\ ~(f x = frag_0)}
        (\b. frag_cmul a (f b)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term "FINITE {x | x IN k /\\ ~((f:B->A frag) x = frag_0)}")),6,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,8,14;
      ~FINITE {x | x IN k /\ ~(f x = frag_0)}
      ==> frag_cmul a frag_0 =
          (if F
           then iterate frag_add {x | x IN k /\ ~(f x = frag_0)}
                (\b. frag_cmul a (f b))
           else frag_0) [15]
      proof
        assume ~FINITE {x | x IN k /\ ~(f x = frag_0)} [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,16;
      frag_cmul a
      (if FINITE {x | x IN k /\ ~(f x = frag_0)}
       then iterate frag_add {x | x IN k /\ ~(f x = frag_0)} f
       else frag_0) =
      (if FINITE {x | x IN k /\ ~(f x = frag_0)}
       then iterate frag_add {x | x IN k /\ ~(f x = frag_0)}
            (\b. frag_cmul a (f b))
       else frag_0) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,15;
      frag_cmul a
      (if FINITE (support frag_add f k)
       then iterate frag_add (support frag_add f k) f
       else neutral frag_add) =
      (if FINITE (support frag_add (\b. frag_cmul a (f b)) k)
       then iterate frag_add
            (support frag_add (\b. frag_cmul a (f b)) k)
            (\b. frag_cmul a (f b))
       else neutral frag_add) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [support;
  NEUTRAL_FRAG_ADD;
  FRAG_MODULE (parse_term "frag_cmul a c = frag_0 <=> a = &0 \\/ c = frag_0")]),6,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),6,18;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FRAG_SUPPORT_SUM = Miz3_inline.prove
 (`!f:B->A frag k.
        frag_support(iterate frag_add k f) SUBSET
        UNIONS {frag_support(f i) | i IN k}`,
  ("@binding:Library/frag.ml:198:4:FRAG_SUPPORT_SUM:0", {miz|(!(f :B->(A)frag).
 !k.
     frag_support (iterate frag_add k f) SUBSET
     UNIONS {frag_support (f i) | i IN k}) [1]
proof
  !k (f :B->(A)frag).
      frag_support (iterate frag_add k (f :B->(A)frag)) SUBSET
      UNIONS {frag_support ((f :B->(A)frag) i) | i IN k} [2]
  proof
    let k be B->bool;
    let f be B->(A)frag;
    FINITE (support frag_add f k)
    ==> frag_support (iterate frag_add (support frag_add f k) f) SUBSET
    UNIONS {frag_support (f i) | i IN k} [3]
    proof
      assume FINITE (support frag_add f k) [4];
      !x k.
          FINITE k
          ==> ~(x IN k)
          ==> frag_support (iterate frag_add k f) SUBSET
              UNIONS (IMAGE (\i. frag_support (f i)) k)
          ==> frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
              UNIONS
              (frag_support (f x) INSERT
               IMAGE (\i. frag_support (f i)) k) [5]
      proof
        let x be B;
        let k be B->bool;
        assume FINITE k [6];
        assume ~(x IN k) [7];
        assume frag_support (iterate frag_add k f) SUBSET
               UNIONS (IMAGE (\i. frag_support (f i)) k) [8];
        frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
        frag_support (f x) UNION frag_support (iterate frag_add k f)
        ==> frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
            UNIONS
            (frag_support (f x) INSERT
             IMAGE (\i. frag_support (f i)) k) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),8,7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_ADD)) lhand) snd)),8,7,6,9;
      !x k.
          frag_support (iterate frag_add k f) SUBSET
          UNIONS (IMAGE (\i. frag_support (f i)) k) /\
          ~(x IN k) /\
          FINITE k
          ==> frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
              UNIONS
              (frag_support (f x) INSERT
               IMAGE (\i. frag_support (f i)) k) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),5;
      frag_support (frag_0 :(A)frag) SUBSET UNIONS {} /\
      (!x k.
           frag_support (iterate frag_add k f) SUBSET
           UNIONS (IMAGE (\i. frag_support (f i)) k) /\
           ~(x IN k) /\
           FINITE k
           ==> frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
               UNIONS
               (frag_support (f x) INSERT
                IMAGE (\i. frag_support (f i)) k)) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET]),10;
      frag_support (neutral frag_add) SUBSET
      UNIONS {frag_support (f i) | i IN {}} /\
      (!x k.
           frag_support (iterate frag_add k f) SUBSET
           UNIONS {frag_support (f i) | i IN k} /\
           ~(x IN k) /\
           FINITE k
           ==> frag_support (frag_add (f x) (iterate frag_add k f)) SUBSET
               UNIONS {frag_support (f i) | i IN x INSERT k}) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIMPLE_IMAGE; IMAGE_CLAUSES; NEUTRAL_FRAG_ADD]),11;
      frag_support (iterate frag_add {} f) SUBSET
      UNIONS {frag_support (f i) | i IN {}} /\
      (!x k.
           frag_support (iterate frag_add k f) SUBSET
           UNIONS {frag_support (f i) | i IN k} /\
           ~(x IN k) /\
           FINITE k
           ==> frag_support (iterate frag_add (x INSERT k) f) SUBSET
               UNIONS {frag_support (f i) | i IN x INSERT k}) [13]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),12;
      !k.
          FINITE k
          ==> frag_support (iterate frag_add k f) SUBSET
              UNIONS {frag_support (f i) | i IN k} [14]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),13;
      FINITE (support frag_add f k)
      ==> frag_support (iterate frag_add (support frag_add f k) f) SUBSET
          UNIONS {frag_support (f i) | i | i IN support frag_add f k} [15]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "support frag_add (f:B->A frag) k"), (parse_term "k:B->bool"))),14;
      frag_support (iterate frag_add (support frag_add f k) f) SUBSET
      UNIONS {frag_support (f i) | i | i IN support frag_add f k} [16]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,15;
      IMAGE (\i. frag_support (f i)) (support frag_add f k) SUBSET
      IMAGE (\i. frag_support (f i)) k [17]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUPPORT_SUBSET; IMAGE_SUBSET]),4;
      UNIONS (IMAGE (\i. frag_support (f i)) (support frag_add f k)) SUBSET
      UNIONS (IMAGE (\i. frag_support (f i)) k) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUBSET_UNIONS),4,17;
      UNIONS {frag_support (f i) | i | i IN support frag_add f k} SUBSET
      UNIONS {frag_support (f i) | i IN k} [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),4,18;
      frag_support (iterate frag_add (support frag_add f k) f) SUBSET
      UNIONS {frag_support (f i) | i | i IN support frag_add f k} /\
      UNIONS {frag_support (f i) | i | i IN support frag_add f k} SUBSET
      UNIONS {frag_support (f i) | i IN k} [20]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,16,19;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term
     "UNIONS {frag_support (f i) |i| i IN support frag_add (f:B->A frag) k}")),4,20;
    ~FINITE (support frag_add f k)
    ==> frag_support frag_0 SUBSET UNIONS {frag_support (f i) | i IN k} [21]
    proof
      assume ~FINITE (support frag_add f k) [22];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET]),22;
    frag_support
    (if FINITE (support frag_add f k)
     then iterate frag_add (support frag_add f k) f
     else frag_0) SUBSET
    UNIONS {frag_support (f i) | i IN k} [23]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,21;
    frag_support
    (if FINITE (support frag_add f k)
     then iterate frag_add (support frag_add f k) f
     else neutral frag_add) SUBSET
    UNIONS {frag_support (f i) | i IN k} [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEUTRAL_FRAG_ADD]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let frag_extend = new_definition
 `frag_extend (f:A->B frag) x =
        iterate frag_add (frag_support x)
            (\a. frag_cmul (dest_frag x a) (f a))`;;

let FRAG_EXTEND = Miz3_inline.prove
 (`!f:A->B frag x.
        frag_extend f x =
        iterate frag_add UNIV (\a. frag_cmul (dest_frag x a) (f a))`,
  ("@binding:Library/frag.ml:225:4:FRAG_EXTEND:0", {miz|!(f:A->(B)frag) x. (frag_extend f x =
iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
proof
  let f be A->(B)frag;
  let x be (A)frag;
  now [sufficient5]
    let x' be A;
    assume dest_frag x x' = &0 [hyp];
    thus frag_cmul (&0) (f x') = frag_0 by CONV_TAC FRAG_MODULE, hyp;
  end;
  forall x'. dest_frag x x' = &0 ==> frag_cmul (&0) (f x') = frag_0 [sufficient4] by REPEAT STRIP_TAC, sufficient5;
  {x' | ~(frag_cmul (dest_frag x x') (f x') = frag_0)} SUBSET
  {a | ~(dest_frag x a = &0)} [sufficient3] by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM], sufficient4;
  support frag_add (\a. frag_cmul (dest_frag x a) (f a)) (:A) SUBSET
  frag_support x [sufficient2] by REWRITE_TAC [support; NEUTRAL_FRAG_ADD; frag_support; IN_UNIV], sufficient3;
  iterate frag_add (frag_support x) (\a. frag_cmul (dest_frag x a) (f a)) =
  iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)) [sufficient] by MATCH_MP_TAC (MATCH_MP ITERATE_UNIV MONOIDAL_FRAG_ADD), sufficient2;
qed by REWRITE_TAC [frag_extend], sufficient;
|miz}));;

let FRAG_EXTEND_0 = Miz3_inline.prove
 (`!f:A->B frag. frag_extend f frag_0 = frag_0`,
  ("@binding:Library/frag.ml:235:4:FRAG_EXTEND_0:0", {miz|!(f:A->(B)frag). (frag_extend f frag_0 = frag_0)
proof
  (!(f :A->(B)frag).
   iterate frag_add {} (\a. frag_cmul (dest_frag frag_0 a) (f a)) =
   frag_0) [sufficient] by REWRITE_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD];
qed by REWRITE_TAC [frag_extend; FRAG_SUPPORT_0], sufficient;
|miz}));;

let FRAG_EXTEND_OF = Miz3_inline.prove
 (`!f:A->B frag a. frag_extend f (frag_of a) = f a`,
  ("@binding:Library/frag.ml:241:4:FRAG_EXTEND_OF:0", {miz|!(f:A->(B)frag) a. (frag_extend f (frag_of a) = f a)
proof
  (!(f :A->(B)frag).
   forall a.
       (if a IN {}
        then neutral frag_add
        else frag_add (frag_cmul (dest_frag (frag_of a) a) (f a))
             (neutral frag_add)) =
       f a) [sufficient2] by (REWRITE_TAC [NOT_IN_EMPTY; NEUTRAL_FRAG_ADD; DEST_FRAG_OF] THEN CONV_TAC FRAG_MODULE);
  (!(f :A->(B)frag).
   forall a.
       iterate frag_add {a}
       (\a'. frag_cmul (dest_frag (frag_of a) a') (f a')) =
       f a) [sufficient] by SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_EMPTY], sufficient2;
qed by REWRITE_TAC [frag_extend; FRAG_SUPPORT_OF], sufficient;
|miz}));;

let FRAG_EXTEND_CMUL = Miz3_inline.prove
 (`!f:A->B frag c x.
        frag_extend f (frag_cmul c x) = frag_cmul c (frag_extend f x)`,
  ("@binding:Library/frag.ml:248:4:FRAG_EXTEND_CMUL:0", {miz|(!(f :A->(B)frag).
 !c x. frag_extend f (frag_cmul c x) = frag_cmul c (frag_extend f x)) [1]
proof
  !c (f :A->(B)frag) x.
      frag_extend (f :A->(B)frag) (frag_cmul c x) =
      frag_cmul c (frag_extend (f :A->(B)frag) x) [2]
  proof
    let c be int;
    let f be A->(B)frag;
    let x be (A)frag;
    c = (int_of_num 0)
    ==> frag_extend f (frag_cmul c x) = frag_cmul c (frag_extend f x) [3]
    proof
      assume c = (int_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0"); FRAG_EXTEND_0]),4;
    ~(c = (int_of_num 0))
    ==> frag_extend f (frag_cmul c x) = frag_cmul c (frag_extend f x) [5]
    proof
      assume ~(c = (int_of_num 0)) [6];
      iterate frag_add
      {a | ~(int_mul c (dest_frag x a) = (int_of_num 0))}
      (\a. frag_cmul (int_mul c (dest_frag x a)) (f a)) =
      frag_cmul c
      (iterate frag_add {a | ~(dest_frag x a = (int_of_num 0))}
      (\a. frag_cmul (dest_frag x a) (f a))) [7] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_ENTIRE;
  FRAG_CMUL_SUM;
  FRAG_MODULE
    (parse_term "frag_cmul (a * b) c = frag_cmul a (frag_cmul b c)")]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [frag_extend; frag_support; DEST_FRAG_CMUL]),6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FRAG_EXTEND_NEG = Miz3_inline.prove
 (`!f:A->B frag x.
        frag_extend f (frag_neg x) = frag_neg(frag_extend f x)`,
  ("@binding:Library/frag.ml:257:4:FRAG_EXTEND_NEG:0", {miz|!(f:A->(B)frag) x. (frag_extend f (frag_neg x) = frag_neg (frag_extend f x)) by REWRITE_TAC [FRAG_MODULE `frag_neg x = frag_cmul (-- &1) x`; FRAG_EXTEND_CMUL];
|miz}));;

let FRAG_EXTEND_ADD = Miz3_inline.prove
 (`!f:A->B frag x y.
        frag_extend f (frag_add x y) =
        frag_add (frag_extend f x) (frag_extend f y)`,
  ("@binding:Library/frag.ml:263:4:FRAG_EXTEND_ADD:0", {miz|!(f:A->(B)frag) x y. (frag_extend f (frag_add x y) =
frag_add (frag_extend f x) (frag_extend f y))
proof
  let f be A->(B)frag;
  let x y be (A)frag;
  FINITE (support frag_add (\a. frag_cmul (dest_frag x a) (f a)) (:A)) /\
  FINITE (support frag_add (\a. frag_cmul (dest_frag y a) (f a)) (:A)) [first]
  proof
    FINITE {x' | ~(frag_cmul (dest_frag x x') (f x') = frag_0)} /\
    FINITE {x | ~(frag_cmul (dest_frag y x) (f x) = frag_0)} [sufficient4]
    proof
      thus FINITE {x' | ~(frag_cmul (dest_frag x x') (f x') = frag_0)}
      proof
        exists t.
            FINITE t /\
            {x' | ~(frag_cmul (dest_frag x x') (f x') = frag_0)} SUBSET t [sufficient8]
        proof
          take frag_support x;
          now [sufficient11]
            let x' be A;
            assume dest_frag x x' = &0 [hyp2];
            thus frag_cmul (&0) (f x') = frag_0 by CONV_TAC FRAG_MODULE, hyp2;
          end;
          forall x'. dest_frag x x' = &0 ==> frag_cmul (&0) (f x') = frag_0 [sufficient10] by REPEAT STRIP_TAC, sufficient11;
          {x' | ~(frag_cmul (dest_frag x x') (f x') = frag_0)} SUBSET
          frag_support x [sufficient9] by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; frag_support], sufficient10;
        qed by REWRITE_TAC [FINITE_FRAG_SUPPORT], sufficient9;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient8;
      thus FINITE {x | ~(frag_cmul (dest_frag y x) (f x) = frag_0)}
      proof
        exists t.
            FINITE t /\
            {x | ~(frag_cmul (dest_frag y x) (f x) = frag_0)} SUBSET t [sufficient5]
        proof
          take frag_support y;
          forall x. dest_frag y x = &0 ==> frag_cmul (&0) (f x) = frag_0 [sufficient7]
          proof
            let x be A;
            assume dest_frag y x = &0 [hyp];
          qed by CONV_TAC FRAG_MODULE, hyp;
          {x | ~(frag_cmul (dest_frag y x) (f x) = frag_0)} SUBSET frag_support y [sufficient6] by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; frag_support], sufficient7;
        qed by REWRITE_TAC [FINITE_FRAG_SUPPORT], sufficient6;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient5;
    end;
  qed by REWRITE_TAC [support; NEUTRAL_FRAG_ADD; IN_UNIV], sufficient4;
  iterate frag_add (:A)
  (\x'.
       frag_add (frag_cmul (dest_frag x x') (f x'))
       (frag_cmul (dest_frag y x') (f x'))) =
  frag_add (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
  (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a)))
  ==> iterate frag_add (:A)
      (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) =
      frag_add
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))) [second]
  proof
    forall x'.
        x' IN (:A)
        ==> (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) x' =
            (\x'.
                 frag_add (frag_cmul (dest_frag x x') (f x'))
                 (frag_cmul (dest_frag y x') (f x')))
            x' [sufficient13] by (REWRITE_TAC [IN_UNIV] THEN CONV_TAC FRAG_MODULE);
    iterate frag_add (:A)
    (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) =
    iterate frag_add (:A)
    (\x'.
         frag_add (frag_cmul (dest_frag x x') (f x'))
         (frag_cmul (dest_frag y x') (f x'))) [sufficient12] by MATCH_MP_TAC (MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD), sufficient13;
  qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient12;
  (FINITE (support frag_add (\a. frag_cmul (dest_frag x a) (f a)) (:A)) /\
   FINITE (support frag_add (\a. frag_cmul (dest_frag y a) (f a)) (:A))
   ==> iterate frag_add (:A)
       (\x'.
            frag_add (frag_cmul (dest_frag x x') (f x'))
            (frag_cmul (dest_frag y x') (f x'))) =
       frag_add
       (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
       (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))))
  ==> iterate frag_add (:A)
      (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) =
      frag_add
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))) [sufficient3] by ANTS_TAC, first, second;
  (FINITE (support frag_add (\a. frag_cmul (dest_frag x a) (f a)) (:A)) /\
   FINITE (support frag_add (\a. frag_cmul (dest_frag y a) (f a)) (:A))
   ==> iterate frag_add (:A)
       (\x'.
            frag_add ((\a. frag_cmul (dest_frag x a) (f a)) x')
            ((\a. frag_cmul (dest_frag y a) (f a)) x')) =
       frag_add
       (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
       (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))))
  ==> iterate frag_add (:A)
      (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) =
      frag_add
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
      (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))) [sufficient2] by REWRITE_TAC [], sufficient3;
  iterate frag_add (:A)
  (\a. frag_cmul (dest_frag (frag_add x y) a) (f a)) =
  frag_add (iterate frag_add (:A) (\a. frag_cmul (dest_frag x a) (f a)))
  (iterate frag_add (:A) (\a. frag_cmul (dest_frag y a) (f a))) [sufficient] by W
    ((o)
       ((o)
          ((o) MP_TAC
             (PART_MATCH ((o) rand rand)
                (MATCH_MP ITERATE_OP_GEN MONOIDAL_FRAG_ADD))) rand) snd), sufficient2;
qed by REWRITE_TAC [FRAG_EXTEND], sufficient;
|miz}));;

let FRAG_EXTEND_SUB = Miz3_inline.prove
 (`!f:A->B frag x y.
        frag_extend f (frag_sub x y) =
        frag_sub (frag_extend f x) (frag_extend f y)`,
  ("@binding:Library/frag.ml:282:4:FRAG_EXTEND_SUB:0", {miz|!(f:A->(B)frag) x y. (frag_extend f (frag_sub x y) =
frag_sub (frag_extend f x) (frag_extend f y)) by REWRITE_TAC [FRAG_MODULE `frag_sub x y = frag_add x (frag_cmul (-- &1) y)`; FRAG_EXTEND_CMUL; FRAG_EXTEND_ADD];
|miz}));;

let FRAG_EXTEND_SUM = Miz3_inline.prove
 (`!f:A->B frag g k:C->bool.
        FINITE k
        ==> frag_extend f (iterate frag_add k g) =
            iterate frag_add k (frag_extend f o g)`,
  ("@binding:Library/frag.ml:290:4:FRAG_EXTEND_SUM:0", {miz|!(f:A->(B)frag) (g:C->(A)frag) k. (FINITE k
==> frag_extend f (iterate frag_add k g) =
    iterate frag_add k (frag_extend f o g))
proof
  let f be A->(B)frag;
  let g be C->(A)frag;
  frag_extend f (iterate frag_add {} g) =
  iterate frag_add {} (frag_extend f o g) /\
  (forall x k.
       frag_extend f (iterate frag_add k g) =
       iterate frag_add k (frag_extend f o g) /\
       ~(x IN k) /\
       FINITE k
       ==> frag_extend f (iterate frag_add (x INSERT k) g) =
           iterate frag_add (x INSERT k) (frag_extend f o g)) [sufficient] by SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD; FRAG_EXTEND_0; FRAG_EXTEND_ADD; o_THM];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let FRAG_EXTEND_EQ = Miz3_inline.prove
 (`!(g:A->B frag) h c.
        (!f. f IN frag_support c ==> g f = h f)
        ==> frag_extend g c = frag_extend h c`,
  ("@binding:Library/frag.ml:300:4:FRAG_EXTEND_EQ:0", {miz|!(g:A->(B)frag) h c. ((forall f. f IN frag_support c ==> g f = h f)
==> frag_extend g c = frag_extend h c)
proof
  let g h be A->(B)frag;
  let c be (A)frag;
  assume forall f. f IN frag_support c ==> g f = h f [hyp];
  forall x.
      x IN frag_support c
      ==> (\a. frag_cmul (dest_frag c a) (g a)) x =
          (\a. frag_cmul (dest_frag c a) (h a)) x [sufficient2] by ASM_SIMP_TAC [], hyp;
  iterate frag_add (frag_support c) (\a. frag_cmul (dest_frag c a) (g a)) =
  iterate frag_add (frag_support c) (\a. frag_cmul (dest_frag c a) (h a)) [sufficient] by MATCH_MP_TAC (MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD), sufficient2;
qed by REWRITE_TAC [frag_extend], sufficient;
|miz}));;

let FRAG_EXTEND_EQ_0 = Miz3_inline.prove
 (`!(f:A->B frag) c.
        (!a. a IN frag_support c ==> f a = frag_0)
        ==> frag_extend f c = frag_0`,
  ("@binding:Library/frag.ml:308:4:FRAG_EXTEND_EQ_0:0", {miz|!(f:A->(B)frag) c. ((forall a. a IN frag_support c ==> f a = frag_0)
==> frag_extend f c = frag_0)
proof
  let f be A->(B)frag;
  let c be (A)frag;
  assume forall a. a IN frag_support c ==> f a = frag_0 [hyp];
  forall x.
      x IN frag_support c
      ==> frag_cmul (dest_frag c x) (frag_0 :(B)frag) = (frag_0 :(B)frag) [sufficient4]
  proof
    let x be A;
    assume x IN frag_support c [hyp2];
  qed by CONV_TAC FRAG_MODULE, hyp, hyp2;
  forall x.
      x IN frag_support c
      ==> (\a. frag_cmul (dest_frag c a) (f a)) x = neutral frag_add [sufficient3] by ASM_SIMP_TAC [NEUTRAL_FRAG_ADD], hyp, sufficient4;
  iterate frag_add (frag_support c) (\a. frag_cmul (dest_frag c a) (f a)) =
  neutral frag_add [sufficient2] by MATCH_MP_TAC (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD), sufficient3;
  iterate frag_add (frag_support c) (\a. frag_cmul (dest_frag c a) (f a)) =
  frag_0 [sufficient] by REWRITE_TAC [GSYM NEUTRAL_FRAG_ADD], sufficient2;
qed by REWRITE_TAC [frag_extend], sufficient;
|miz}));;

let FRAG_SUPPORT_FRAG_EXTEND = Miz3_inline.prove
 (`!f:A->B frag c.
        frag_support(frag_extend f c) SUBSET
        UNIONS {frag_support(f a) | a IN frag_support c}`,
  ("@binding:Library/frag.ml:318:4:FRAG_SUPPORT_FRAG_EXTEND:0", {miz|!(f:A->(B)frag) c. (frag_support (frag_extend f c) SUBSET
UNIONS {frag_support (f a) | a IN frag_support c})
proof
  let f be A->(B)frag;
  let c be (A)frag;
  forall x.
      x IN frag_support c
      ==> (\i. frag_support (frag_cmul (dest_frag c i) (f i))) x SUBSET
          (\a. frag_support (f a)) x [sufficient5] by REWRITE_TAC [FRAG_SUPPORT_CMUL];
  UNIONS
  (IMAGE (\i. frag_support (frag_cmul (dest_frag c i) (f i)))
  (frag_support c)) SUBSET
  UNIONS (IMAGE (\a. frag_support (f a)) (frag_support c)) [sufficient4] by MATCH_MP_TAC UNIONS_MONO_IMAGE, sufficient5;
  UNIONS
  {frag_support ((\a. frag_cmul (dest_frag c a) (f a)) i) | i | i IN
                                                                frag_support
                                                                c} SUBSET
  UNIONS {frag_support (f a) | a IN frag_support c} [sufficient3] by REWRITE_TAC [SIMPLE_IMAGE], sufficient4;
  frag_support
  (iterate frag_add (frag_support c)
  (\a. frag_cmul (dest_frag c a) (f a))) SUBSET
  UNIONS
  {frag_support ((\a. frag_cmul (dest_frag c a) (f a)) i) | i | i IN
                                                                frag_support
                                                                c}
  ==> frag_support
      (iterate frag_add (frag_support c)
      (\a. frag_cmul (dest_frag c a) (f a))) SUBSET
      UNIONS {frag_support (f a) | a IN frag_support c} [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS), sufficient3;
  frag_support
  (iterate frag_add (frag_support c)
  (\a. frag_cmul (dest_frag c a) (f a))) SUBSET
  UNIONS {frag_support (f a) | a IN frag_support c} [sufficient] by W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_SUM)) lhand) snd), sufficient2;
qed by REWRITE_TAC [frag_extend], sufficient;
|miz}));;

let FRAG_EXPANSION = Miz3_inline.prove
 (`!x:A frag. x = frag_extend frag_of x`,
  ("@binding:Library/frag.ml:328:4:FRAG_EXPANSION:0", {miz|(!(x :(A)frag). x = frag_extend frag_of x) [1]
proof
  let x be (A)frag;
  !b.
      dest_frag x b =
      dest_frag
      (iterate frag_add (frag_support x)
      (\a. frag_cmul (dest_frag x a) (frag_of a)))
      b [2]
  proof
    let b be A;
    !a k.
    dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) /\
    ~(a IN k) /\
    FINITE k
    ==> int_add
    (int_mul (dest_frag x a)
    (if b = a then (int_of_num 1) else (int_of_num 0)))
    (if b IN k then dest_frag x b else (int_of_num 0)) =
    (if b IN a INSERT k then dest_frag x b else (int_of_num 0)) [3]
    proof
      let a be A;
      let k be A->bool;
      b = a
      ==> dest_frag
          (iterate frag_add k
          (\a. frag_cmul (dest_frag x a) (frag_of a)))
          b =
          (if b IN k then dest_frag x b else (int_of_num 0)) /\
          ~(a IN k) /\
          FINITE k
      ==> int_add
          (int_mul (dest_frag x a)
          (if b = a then (int_of_num 1) else (int_of_num 0)))
          (if b IN k then dest_frag x b else (int_of_num 0)) =
          (if b IN a INSERT k then dest_frag x b else (int_of_num 0)) [4]
      proof
        assume b = a [5];
        dest_frag
        (iterate frag_add k
        (\a. frag_cmul (dest_frag x a) (frag_of a)))
        a =
        (if a IN k then dest_frag x a else (int_of_num 0)) /\
        ~(a IN k) /\
        FINITE k
        ==> int_add (int_mul (dest_frag x a) (int_of_num 1))
            (int_of_num 0) =
            dest_frag x a [6] by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),5;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_INSERT]),5,6;
      ~(b = a)
      ==> dest_frag
          (iterate frag_add k
          (\a. frag_cmul (dest_frag x a) (frag_of a)))
          b =
          (if b IN k then dest_frag x b else (int_of_num 0)) /\
          ~(a IN k) /\
          FINITE k
      ==> int_add
          (int_mul (dest_frag x a)
          (if b = a then (int_of_num 1) else (int_of_num 0)))
          (if b IN k then dest_frag x b else (int_of_num 0)) =
          (if b IN a INSERT k then dest_frag x b else (int_of_num 0)) [7]
      proof
        assume ~(b = a) [8];
        dest_frag
        (iterate frag_add k
        (\a. frag_cmul (dest_frag x a) (frag_of a)))
        b =
        (if b IN k then dest_frag x b else (int_of_num 0)) /\
        ~(a IN k) /\
        FINITE k
        ==> int_add (int_mul (dest_frag x a) (int_of_num 0))
            (if b IN k then dest_frag x b else (int_of_num 0)) =
            (if b IN k then dest_frag x b else (int_of_num 0)) [9]
          by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_INSERT]),8,9;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b:A = a")),4,7;
    !x' k.
    dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) /\
    ~(x' IN k) /\
    FINITE k
    ==> int_add
    (int_mul (dest_frag x x')
    (if b = x' then (int_of_num 1) else (int_of_num 0)))
    (if b IN k then dest_frag x b else (int_of_num 0)) =
    (if b IN x' INSERT k then dest_frag x b else (int_of_num 0)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "k:A->bool"]),3;
    !x' k.
    dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) /\
    ~(x' IN k) /\
    FINITE k
    ==> dest_frag
    (frag_add (frag_cmul (dest_frag x x') (frag_of x'))
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a))))
    b =
    (if b IN x' INSERT k then dest_frag x b else (int_of_num 0)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF]),10;
    dest_frag (neutral frag_add) b =
    (if b IN {} then dest_frag x b else (int_of_num 0)) /\
    (!x' k.
    dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) /\
    ~(x' IN k) /\
    FINITE k
    ==> dest_frag
    (frag_add (frag_cmul (dest_frag x x') (frag_of x'))
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a))))
    b =
    (if b IN x' INSERT k then dest_frag x b else (int_of_num 0))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; NEUTRAL_FRAG_ADD; DEST_FRAG_0]),11;
    dest_frag (iterate frag_add {} (\a. frag_cmul (dest_frag x a) (frag_of a))) b =
    (if b IN {} then dest_frag x b else (int_of_num 0)) /\
    (!x' k.
    dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) /\
    ~(x' IN k) /\
    FINITE k
    ==> dest_frag
    (iterate frag_add (x' INSERT k)
    (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN x' INSERT k then dest_frag x b else (int_of_num 0))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),12;
    !k.
    FINITE k
    ==> dest_frag
    (iterate frag_add k (\a. frag_cmul (dest_frag x a) (frag_of a)))
    b =
    (if b IN k then dest_frag x b else (int_of_num 0)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),13;
    dest_frag x b =
    (if ~(dest_frag x b = (int_of_num 0)) then dest_frag x b else (int_of_num 0)) [15]
      from MESON_TAC [];
    dest_frag x b =
    (if b IN frag_support x then dest_frag x b else (int_of_num 0)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; IN_ELIM_THM]),15;
  qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!k. FINITE k\n        ==> dest_frag(iterate frag_add k\n                        (\\a:A. frag_cmul (dest_frag x a) (frag_of a))) b =\n            if b IN k then dest_frag x b else &0")
  (fun th -> SIMP_TAC [th; FINITE_FRAG_SUPPORT])),14,16;
  !x'.
      dest_frag x x' =
      dest_frag
      (iterate frag_add (frag_support x)
      (\a. frag_cmul (dest_frag x a) (frag_of a)))
      x' [17] by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "b:A")),2;
  dest_frag x =
  dest_frag
  (iterate frag_add (frag_support x)
  (\a. frag_cmul (dest_frag x a) (frag_of a))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [o_THM; FUN_EQ_THM; I_THM]),17;
  x =
  iterate frag_add (frag_support x)
  (\a. frag_cmul (dest_frag x a) (frag_of a)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [frag_tybij] (parse_term "dest_frag x = dest_frag y ==> x = y"))),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend]),19;
|miz}));;

let FRAG_CLOSURE_SUB_CMUL = Miz3_inline.prove
 (`!P:A frag->bool.
        P frag_0 /\
        (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2))
        ==> !a c. P c ==> P(frag_cmul a c)`,
  ("@binding:Library/frag.ml:348:4:FRAG_CLOSURE_SUB_CMUL:0", {miz|!(P:(A)frag->bool). (P frag_0 /\ (forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2))
==> (forall a c. P c ==> P (frag_cmul a c)))
proof
  let P be (A)frag->bool;
  assume P frag_0 /\ (forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2)) [hyp];
  forall c. P c ==> (forall a. P (frag_cmul a c)) [sufficient2]
  proof
    let c be (A)frag;
    assume P c [hyp2];
    forall n. P (frag_cmul (&n) c) [fact]
    proof
      P (frag_cmul (&0) c) [base] by ASM_SIMP_TAC
        [DEST_FRAG_0; FRAG_MODULE `frag_cmul (&0) x = frag_0`], hyp;
      now [step]
        let n be num;
        assume P (frag_cmul (&n) c) [hyp5];
        thus P (frag_cmul (&(SUC n)) c)
        proof
          P (frag_sub (frag_cmul (&n) c) (frag_sub frag_0 c)) [sufficient8] by ASM_SIMP_TAC
            [DEST_FRAG_0; FRAG_MODULE `frag_cmul (&0) x = frag_0`], hyp, hyp2, hyp5;
        qed by REWRITE_TAC
          [GSYM INT_OF_NUM_SUC;
          FRAG_MODULE
            `frag_cmul (a + &1) x = frag_sub (frag_cmul a x) (frag_sub frag_0 x)`], sufficient8;
      end;
    qed by INDUCT_TAC, base, step;
    let a be int;
    now [first]
      assume &0 <= a [hyp3];
      thus P (frag_cmul a c)
      proof
        forall a. &0 <= a ==> P (frag_cmul a c) [sufficient4] by ASM_SIMP_TAC [GSYM INT_FORALL_POS], fact;
        &0 <= a ==> P (frag_cmul a c) [sufficient3] by SPEC_TAC (`a:int`, `a:int`), hyp, hyp2, fact, sufficient4;
      qed by MATCH_MP_TAC, sufficient3, hyp3;
    end;
    now [second]
      assume &0 <= --a [hyp4];
      thus P (frag_cmul a c)
      proof
        forall a. &0 <= a ==> P (frag_sub frag_0 (frag_cmul a c)) [sufficient7] by ASM_SIMP_TAC [GSYM INT_FORALL_POS], hyp, fact;
        &0 <= --a ==> P (frag_sub frag_0 (frag_cmul (--a) c)) [sufficient6] by SPEC_TAC (`--a:int`, `a:int`), hyp, hyp2, fact, sufficient7;
        P (frag_sub frag_0 (frag_cmul (--a) c)) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp4;
      qed by ONCE_REWRITE_TAC
        [FRAG_MODULE
           `frag_cmul a x = frag_sub frag_0 (frag_cmul (--a) x)`], sufficient5;
    end;
  qed by DISJ_CASES_TAC (INT_ARITH `&0:int <= a \/ &0 <= --a`), hyp, hyp2, fact, first, second;
  forall c a. P c ==> P (frag_cmul a c) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let FRAG_INDUCTION = Miz3_inline.prove
 (`!P:A frag->bool s.
        P frag_0 /\
        (!a. a IN s ==> P(frag_of a)) /\
        (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2))
        ==> !c. frag_support c SUBSET s ==> P c`,
  ("@binding:Library/frag.ml:370:4:FRAG_INDUCTION:0", {miz|!(P:(A)frag->bool) s. (P frag_0 /\
(forall a. a IN s ==> P (frag_of a)) /\
(forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2))
==> (forall c. frag_support c SUBSET s ==> P c))
proof
  let P be (A)frag->bool;
  let s be A->bool;
  assume P frag_0 /\
  (forall a. a IN s ==> P (frag_of a)) /\
  (forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2)) [hyp];
  P frag_0 [part] by MESON_TAC, hyp;
  forall a. a IN s ==> P (frag_of a) [part2] by MESON_TAC, hyp;
  forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2) [part3] by MESON_TAC, hyp;
  (forall a c. P c ==> P (frag_cmul a c))
  ==> (forall c. frag_support c SUBSET s ==> P c) [sufficient2]
  proof
    assume forall a c. P c ==> P (frag_cmul a c) [hyp2];
    forall c.
        frag_support c SUBSET s
        ==> P
            (iterate frag_add (frag_support c)
            (\a. frag_cmul (dest_frag c a) (frag_of a))) [sufficient4]
    proof
      let c be (A)frag;
      forall x k.
          (k SUBSET s
           ==> P
               (iterate frag_add k
               (\a. frag_cmul (dest_frag c a) (frag_of a)))) /\
          ~(x IN k) /\
          FINITE k
          ==> x IN s /\ k SUBSET s
          ==> P
              (frag_add (frag_cmul (dest_frag c x) (frag_of x))
              (iterate frag_add k
              (\a. frag_cmul (dest_frag c a) (frag_of a)))) [sufficient9]
      proof
        let x be A;
        let k be A->bool;
        assume (k SUBSET s
         ==> P (iterate frag_add k (\a. frag_cmul (dest_frag c a) (frag_of a)))) /\
        ~(x IN k) /\
        FINITE k [hyp3];
        k SUBSET s
        ==> P (iterate frag_add k (\a. frag_cmul (dest_frag c a) (frag_of a))) [part4] by MESON_TAC, hyp3;
        ~(x IN k) [part5] by MESON_TAC, hyp3;
        FINITE k [part6] by MESON_TAC, hyp3;
        assume x IN s /\ k SUBSET s [hyp4];
        x IN s [part7] by MESON_TAC, hyp4;
        k SUBSET s [part8] by MESON_TAC, hyp4;
        P (frag_cmul (dest_frag c x) (frag_of x)) [branch]
        proof
          P (frag_of x) [sufficient11] by ASM SET_TAC [], part, part2, part3, part4, part5, part6, part7, part8;
        qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, part4, part5, part6, part7, part8, sufficient11;
        P (iterate frag_add k (\a. frag_cmul (dest_frag c a) (frag_of a))) [branch2] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, part4, part5, part6, part7, part8, part8;
        P
        (frag_sub (frag_cmul (dest_frag c x) (frag_of x))
        (frag_sub frag_0
        (iterate frag_add k (\a. frag_cmul (dest_frag c a) (frag_of a))))) [sufficient10] by REPEAT (then_ (FIRST_ASSUM MATCH_MP_TAC) CONJ_TAC), part, part2, part3, hyp2, part4, part5, part6, part7, part8, branch, part, branch2;
      qed by ONCE_REWRITE_TAC
        [FRAG_MODULE `frag_add x y = frag_sub x (frag_sub frag_0 y)`], sufficient10;
      ({} SUBSET s ==> P (neutral frag_add)) /\
      (forall x k.
           (k SUBSET s
            ==> P
                (iterate frag_add k
                (\a. frag_cmul (dest_frag c a) (frag_of a)))) /\
           ~(x IN k) /\
           FINITE k
           ==> x INSERT k SUBSET s
           ==> P
               (frag_add (frag_cmul (dest_frag c x) (frag_of x))
               (iterate frag_add k
               (\a. frag_cmul (dest_frag c a) (frag_of a))))) [sufficient8] by ASM_REWRITE_TAC [NEUTRAL_FRAG_ADD; INSERT_SUBSET], part, part2, part3, hyp2, sufficient9;
      ({} SUBSET s
       ==> P
           (iterate frag_add {} (\a. frag_cmul (dest_frag c a) (frag_of a)))) /\
      (forall x k.
           (k SUBSET s
            ==> P
                (iterate frag_add k
                (\a. frag_cmul (dest_frag c a) (frag_of a)))) /\
           ~(x IN k) /\
           FINITE k
           ==> x INSERT k SUBSET s
           ==> P
               (iterate frag_add (x INSERT k)
               (\a. frag_cmul (dest_frag c a) (frag_of a)))) [sufficient7] by SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD], part, part2, part3, hyp2, sufficient8;
      forall k.
          FINITE k
          ==> k SUBSET s
          ==> P
              (iterate frag_add k
              (\a. frag_cmul (dest_frag c a) (frag_of a))) [sufficient6] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient7;
      FINITE (frag_support c)
      ==> frag_support c SUBSET s
      ==> P
          (iterate frag_add (frag_support c)
          (\a. frag_cmul (dest_frag c a) (frag_of a))) [sufficient5] by SPEC_TAC (`frag_support(c:A frag)`, `k:A->bool`), part, part2, part3, hyp2, sufficient6;
    qed by MP_TAC (ISPEC `c:A frag` FINITE_FRAG_SUPPORT), part, part2, part3, hyp2, sufficient5;
    forall c. frag_support c SUBSET s ==> P (frag_extend frag_of c) [sufficient3] by REWRITE_TAC [frag_extend; o_THM], sufficient4;
  qed by GEN_REWRITE_TAC ((o) ((o) BINDER_CONV RAND_CONV) RAND_CONV) [FRAG_EXPANSION], part, part2, part3, hyp2, sufficient3;
  (P frag_0 /\ (forall c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2))
   ==> (forall a c. P c ==> P (frag_cmul a c)))
  ==> (forall c. frag_support c SUBSET s ==> P c) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, sufficient2;
qed by MP_TAC (ISPEC `P:A frag->bool` FRAG_CLOSURE_SUB_CMUL), part, part2, part3, sufficient;
|miz}));;

let FRAG_EXTEND_COMPOSE = Miz3_inline.prove
 (`!(f:B->C frag) (g:A->B) c.
        frag_extend f (frag_extend (frag_of o g) c) = frag_extend (f o g) c`,
  ("@binding:Library/frag.ml:392:4:FRAG_EXTEND_COMPOSE:0", {miz|!(f:B->(C)frag) (g:A->B) c. (frag_extend f (frag_extend (frag_of o g) c) = frag_extend (f o g) c)
proof
  let f be B->(C)frag;
  let g be A->B;
  frag_extend f (frag_extend (frag_of o g) frag_0) =
  frag_extend (f o g) frag_0 /\
  (forall a.
       a IN (:A)
       ==> frag_extend f (frag_extend (frag_of o g) (frag_of a)) =
           frag_extend (f o g) (frag_of a)) /\
  (forall c1 c2.
       frag_extend f (frag_extend (frag_of o g) c1) =
       frag_extend (f o g) c1 /\
       frag_extend f (frag_extend (frag_of o g) c2) =
       frag_extend (f o g) c2
       ==> frag_extend f (frag_extend (frag_of o g) (frag_sub c1 c2)) =
           frag_extend (f o g) (frag_sub c1 c2)) [sufficient2] by SIMP_TAC [FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM];
  forall c.
      frag_support c SUBSET (:A)
      ==> frag_extend f (frag_extend (frag_of o g) c) =
          frag_extend (f o g) c [sufficient] by MATCH_MP_TAC FRAG_INDUCTION, sufficient2;
qed by MATCH_MP_TAC
  (MESON [SUBSET_UNIV]
     `(!c. frag_support c SUBSET UNIV ==> P c) ==> (!c. P c)`), sufficient;
|miz}));;

let FRAG_SPLIT = Miz3_inline.prove
 (`!c s t:A->bool.
        frag_support c SUBSET s UNION t
        ==> ?d e. frag_support d SUBSET s /\ frag_support e SUBSET t /\
                  frag_add d e = c`,
  ("@binding:Library/frag.ml:400:4:FRAG_SPLIT:0", {miz|(!(c :(A)frag).
 !s t.
     frag_support c SUBSET s UNION t
     ==> (?d e.
              frag_support d SUBSET s /\
              frag_support e SUBSET t /\
              frag_add d e = c)) [1]
proof
  !s t (c :(A)frag).
      frag_support (c :(A)frag) SUBSET s UNION t
      ==> (?d e.
               frag_support d SUBSET s /\
               frag_support e SUBSET t /\
               frag_add d e = (c :(A)frag)) [2]
  proof
    let s t be A->bool;
    let c be (A)frag;
    assume frag_support c SUBSET s UNION t [3];
    !a.
    a IN frag_support c
    ==> frag_support (if a IN s then frag_of a else frag_0) SUBSET s [4]
    proof
      let a be A;
      assume a IN frag_support c [5];
      a IN s ==> frag_support (frag_of a) SUBSET s [6]
      proof
        assume a IN s [7];
        {a} SUBSET s [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),3,5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,5,7,8;
      ~(a IN s) ==> frag_support frag_0 SUBSET s [9]
      proof
        assume ~(a IN s) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,5,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,5,6,9;
    UNIONS
    {frag_support ((\f. if f IN s then frag_of f else frag_0) a) | a IN
                                                         frag_support c} SUBSET
    s [11]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])),3,4;
    frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    UNIONS
    {frag_support ((\f. if f IN s then frag_of f else frag_0) a) | a IN
                                                         frag_support c}
    ==> frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    s [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS))),3,11;
    frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    s [13] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND)) lhand)
     snd)),3,12;
    !a.
    a IN frag_support c
    ==> frag_support (if a IN s then frag_0 else frag_of a) SUBSET t [14]
    proof
      let a be A;
      assume a IN frag_support c [15];
      a IN s ==> frag_support frag_0 SUBSET t [16]
      proof
        assume a IN s [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,15,17;
      ~(a IN s) ==> frag_support (frag_of a) SUBSET t [18]
      proof
        assume ~(a IN s) [19];
        {a} SUBSET t [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),3,15,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,15,19,20;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,15,16,18;
    UNIONS
    {frag_support ((\f. if f IN s then frag_0 else frag_of f) a) | a IN
                                                         frag_support c} SUBSET
    t [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])),3,14;
    frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    UNIONS
    {frag_support ((\f. if f IN s then frag_0 else frag_of f) a) | a IN
                                                         frag_support c}
    ==> frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    t [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS))),3,21;
    frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    t [23] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND)) lhand)
     snd)),3,22;
    frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    s /\
    frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    t [24] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,13,23;
    frag_add (frag_0 :(A)frag) (frag_0 :(A)frag) = (frag_0 :(A)frag) [25]
      from CONV_TAC FRAG_MODULE;
    !a.
    a IN s UNION t
    ==> frag_add (if a IN s then frag_of a else frag_0)
    (if a IN s then frag_0 else frag_of a) =
    frag_of a [26]
    proof
      let a be A;
      assume a IN s UNION t [27];
      a IN s
      ==> frag_add (frag_of a) (if T then frag_0 else frag_of a) =
          frag_of a [28]
      proof
        assume a IN s [29];
        frag_add (frag_of a) frag_0 = frag_of a [30]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC FRAG_MODULE),27,29;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),27,29,30;
      ~(a IN s)
      ==> frag_add frag_0 (if F then frag_0 else frag_of a) = frag_of a [31]
      proof
        assume ~(a IN s) [32];
        frag_add frag_0 (frag_of a) = frag_of a [33]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC FRAG_MODULE),27,32;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),27,32,33;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),27,28,31;
    !c1 c2.
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c1)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c1) =
    c1 /\
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c2)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c2) =
    c2
    ==> frag_add
    (frag_sub (frag_extend (\f. if f IN s then frag_of f else frag_0) c1)
    (frag_extend (\f. if f IN s then frag_of f else frag_0) c2))
    (frag_sub (frag_extend (\f. if f IN s then frag_0 else frag_of f) c1)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c2)) =
    frag_sub c1 c2 [34] from CONV_TAC FRAG_MODULE;
    (!a.
    a IN s UNION t
    ==> frag_add (if a IN s then frag_of a else frag_0)
    (if a IN s then frag_0 else frag_of a) =
    frag_of a) /\
    (!c1 c2.
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c1)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c1) =
    c1 /\
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c2)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c2) =
    c2
    ==> frag_add
    (frag_sub
    (frag_extend (\f. if f IN s then frag_of f else frag_0) c1)
    (frag_extend (\f. if f IN s then frag_of f else frag_0) c2))
    (frag_sub
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c1)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c2)) =
    frag_sub c1 c2) [35] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),26,34;
    frag_add (frag_0 :(A)frag) (frag_0 :(A)frag) = (frag_0 :(A)frag) /\
    (!a.
    a IN s UNION t
    ==> frag_add (if a IN s then frag_of a else (frag_0 :(A)frag))
    (if a IN s then (frag_0 :(A)frag) else frag_of a) =
    frag_of a) /\
    (!c1 c2.
    frag_add
    (frag_extend (\f. if f IN s then frag_of f else (frag_0 :(A)frag)) c1)
    (frag_extend (\f. if f IN s then (frag_0 :(A)frag) else frag_of f) c1) =
    c1 /\
    frag_add
    (frag_extend (\f. if f IN s then frag_of f else (frag_0 :(A)frag)) c2)
    (frag_extend (\f. if f IN s then (frag_0 :(A)frag) else frag_of f) c2) =
    c2
    ==> frag_add
    (frag_sub
    (frag_extend (\f. if f IN s then frag_of f else (frag_0 :(A)frag))
    c1)
    (frag_extend (\f. if f IN s then frag_of f else (frag_0 :(A)frag))
    c2))
    (frag_sub
    (frag_extend (\f. if f IN s then (frag_0 :(A)frag) else frag_of f)
    c1)
    (frag_extend (\f. if f IN s then (frag_0 :(A)frag) else frag_of f)
    c2)) =
    frag_sub c1 c2) [36] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),25,35;
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) frag_0)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) frag_0) =
    frag_0 /\
    (!a.
    a IN s UNION t
    ==> frag_add
    (frag_extend (\f. if f IN s then frag_of f else frag_0) (frag_of a))
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) (frag_of a)) =
    frag_of a) /\
    (!c1 c2.
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c1)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c1) =
    c1 /\
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c2)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c2) =
    c2
    ==> frag_add
    (frag_extend (\f. if f IN s then frag_of f else frag_0)
    (frag_sub c1 c2))
    (frag_extend (\f. if f IN s then frag_0 else frag_of f)
    (frag_sub c1 c2)) =
    frag_sub c1 c2) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF]),36;
    !c.
    frag_support c SUBSET s UNION t
    ==> frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) =
    c [38] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FRAG_INDUCTION),37;
    frag_support c SUBSET s UNION t
    ==> frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) =
    c [39]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "c:A frag"), (parse_term "c:A frag"))),38;
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) =
    c [40] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,39;
    (frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    s /\
    frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    t) /\
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) =
    c [41] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,24,40;
    frag_support (frag_extend (\f. if f IN s then frag_of f else frag_0) c) SUBSET
    s /\
    frag_support (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) SUBSET
    t /\
    frag_add (frag_extend (\f. if f IN s then frag_of f else frag_0) c)
    (frag_extend (\f. if f IN s then frag_0 else frag_of f) c) =
    c [42] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC]),3,41;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "frag_extend (\\f. if f IN s then frag_of f else frag_0) c:A frag";
  parse_term
    "frag_extend (\\f. if f IN s then frag_0 else frag_of f) c:A frag"]),3,42;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

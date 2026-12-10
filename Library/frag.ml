(* ========================================================================= *)
(* A formulation of free Abelian groups on :A using a type :(A)frag.         *)
(* ========================================================================= *)

let frag_tybij =
  let th = Miz3_inline.prove
   (`?f:A->int. FINITE {x | ~(f x = &0)}`,
    ("@binding:Library/frag.ml:6:11:__miz3_local_269:0", {miz|?(f:A->int).
    (FINITE:(A->bool)->bool)
    {(x:A) | ~((f:A->int) (x:A) = (int_of_num:num->int)0)} [1]
proof
  (FINITE:(A->bool)->bool)
  {(x:A) | ~((\(x:A). (int_of_num:num->int)0) (x:A) =
             (int_of_num:num->int)0)} [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY])));
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(\\x. &0):A->int")),2;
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
  ("@binding:Library/frag.ml:33:4:FRAG_EQ:0", {miz|!(c1:(A)frag) (c2:(A)frag).
    ((c1:(A)frag) = (c2:(A)frag)) =
    (dest_frag:(A)frag->A->int) (c1:(A)frag) =
    (dest_frag:(A)frag->A->int) (c2:(A)frag) [1] by MESON_TAC [frag_tybij];
|miz}));;

let DEST_FRAG_0 = Miz3_inline.prove
 (`dest_frag(frag_0:A frag) = \x. &0`,
  ("@binding:Library/frag.ml:37:4:DEST_FRAG_0:0", {miz|(dest_frag:(A)frag->A->int) (frag_0:(A)frag) =
(\(x:A). (int_of_num:num->int)0) [1]
proof
  (FINITE:(A->bool)->bool) {(x:A) | (F:bool)} [2]
    by REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_0; GSYM (CONJUNCT2 frag_tybij)]),2;
|miz}));;

let DEST_FRAG_OF = Miz3_inline.prove
 (`!c:A. dest_frag(frag_of c) = \a. if a = c then &1 else &0`,
  ("@binding:Library/frag.ml:42:4:DEST_FRAG_OF:0", {miz|!(c:A).
    (dest_frag:(A)frag->A->int) ((frag_of:A->(A)frag) (c:A)) =
    (\(a:A).
         if (a:A) = (c:A)
         then (int_of_num:num->int)1
         else (int_of_num:num->int)0) [1]
proof
  !(c:A). (FINITE:(A->bool)->bool) {(x:A) | (x:A) = (c:A)} [2]
    by REWRITE_TAC [SING_GSPEC; FINITE_SING];
  !(c:A).
      (FINITE:(A->bool)->bool)
      {(x:A) | ~(if (x:A) = (c:A) then (F:bool) else (T:bool))} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "~(if p then F else T) <=> p")]),2;
  !(c:A).
      (FINITE:(A->bool)->bool)
      {(x:A) | ~(if (x:A) = (c:A)
                 then (int_of_num:num->int)1 = (int_of_num:num->int)0
                 else (int_of_num:num->int)0 = (int_of_num:num->int)0)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),3;
  !(c:A).
      (FINITE:(A->bool)->bool)
      {(x:A) | ~(if (x:A) = (c:A)
                 then ((=):int->int->bool) ((int_of_num:num->int)1)
                 else ((=):int->int->bool) ((int_of_num:num->int)0))
                ((int_of_num:num->int)0)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COND_RATOR]),4;
  !(c:A).
      (FINITE:(A->bool)->bool)
      {(x:A) | ~((if (x:A) = (c:A)
                  then (int_of_num:num->int)1
                  else (int_of_num:num->int)0) =
                 (int_of_num:num->int)0)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COND_RAND]),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_of; GSYM (CONJUNCT2 frag_tybij)]),6;
|miz}));;

let DEST_FRAG_NEG = Miz3_inline.prove
 (`!x:A frag. dest_frag(frag_neg x) = \a. --(dest_frag x a)`,
  ("@binding:Library/frag.ml:50:4:DEST_FRAG_NEG:0", {miz|!(x:(A)frag).
    (dest_frag:(A)frag->A->int)
    ((frag_neg:(A)frag->(A)frag) (x:(A)frag)) =
    (\(a:A).
         (int_neg:int->int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))) [1]
proof
  !(x:(A)frag).
      (FINITE:(A->bool)->bool)
      {(x':A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
                  (int_of_num:num->int)0)} [2]
    by REWRITE_TAC [frag_tybij; ETA_AX];
  !(x:(A)frag).
      (FINITE:(A->bool)->bool)
      {(x':A) | ~((int_neg:int->int)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A)) =
                  (int_of_num:num->int)0)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_NEG_EQ_0]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_neg; GSYM (CONJUNCT2 frag_tybij)]),3;
|miz}));;

let DEST_FRAG_CMUL = Miz3_inline.prove
 (`!c x:A frag. dest_frag(frag_cmul c x) = \a. c * dest_frag x a`,
  ("@binding:Library/frag.ml:55:4:DEST_FRAG_CMUL:0", {miz|!(c:int) (x:(A)frag).
    (dest_frag:(A)frag->A->int)
    ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
    (\(a:A).
         (int_mul:int->int->int) (c:int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))) [1]
proof
  let c be int;
  let x be (A)frag;
  (FINITE:(A->bool)->bool)
  {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
             (int_of_num:num->int)0)} [2]
    by REWRITE_TAC [frag_tybij; ETA_AX];
  ((((/\) :bool->bool->bool)
    ((FINITE :(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (a :A))))))))
   ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(x' :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((int_mul :int->int->int) (c :int))
               (((dest_frag :(A)frag->A->int) (x :(A)frag)) (x' :A))))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (x' :A)))))))
    ((GSPEC :(A->bool)->A->bool)
     (\(v :A).
      (((?) :(A->bool)->bool)
       (\(a :A).
        ((((SETSPEC :A->bool->A->bool) (v :A))
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
            ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
         (a :A)))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; INT_MUL_RZERO]),2;
  ?(t:A->bool).
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      {(x':A) | ~((int_mul:int->int->int) (c:int)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A)) =
                  (int_of_num:num->int)0)} SUBSET
      (t:A->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{a:A | ~(dest_frag x a = &0)}")),3;
  (FINITE:(A->bool)->bool)
  {(x':A) | ~((int_mul:int->int->int) (c:int)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A)) =
              (int_of_num:num->int)0)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_cmul; GSYM (CONJUNCT2 frag_tybij)]),5;
|miz}));;

let DEST_FRAG_ADD = Miz3_inline.prove
 (`!x y:A frag. dest_frag(frag_add x y) = \a. dest_frag x a + dest_frag y a`,
  ("@binding:Library/frag.ml:63:4:DEST_FRAG_ADD:0", {miz|!(x:(A)frag) (y:(A)frag).
    (dest_frag:(A)frag->A->int)
    ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) =
    (\(a:A).
         (int_add:int->int->int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))) [1]
proof
  let x y be (A)frag;
  (FINITE:(A->bool)->bool)
  ({(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
              (int_of_num:num->int)0)} UNION
   {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
              (int_of_num:num->int)0)}) [2]
    by REWRITE_TAC [FINITE_UNION; frag_tybij; ETA_AX];
  (FINITE:(A->bool)->bool)
  ({(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
              (int_of_num:num->int)0)} UNION
   {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
              (int_of_num:num->int)0)}) /\
  (!(x':A).
       ~((int_add:int->int->int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
         (int_of_num:num->int)0)
       ==> ~((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
             (int_of_num:num->int)0) \/
           ~((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A) =
             (int_of_num:num->int)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_ADD_LID]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(A->bool)->bool)
     ((((UNION) :(A->bool)->(A->bool)->A->bool)
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(a :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             (((~) :bool->bool)
              ((((=) :int->int->bool)
                (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
               ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
            (a :A)))))))
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(a :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            (((~) :bool->bool)
             ((((=) :int->int->bool)
               (((dest_frag :(A)frag->A->int) (y :(A)frag)) (a :A)))
              ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
           (a :A)))))))))
   ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(x' :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((int_add :int->int->int)
                (((dest_frag :(A)frag->A->int) (x :(A)frag)) (x' :A)))
               (((dest_frag :(A)frag->A->int) (y :(A)frag)) (x' :A))))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (x' :A)))))))
    ((((UNION) :(A->bool)->(A->bool)->A->bool)
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(a :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            (((~) :bool->bool)
             ((((=) :int->int->bool)
               (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
              ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
           (a :A)))))))
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((dest_frag :(A)frag->A->int) (y :(A)frag)) (a :A)))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (a :A))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION]),3;
  ?(t:A->bool).
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      {(x':A) | ~((int_add:int->int->int)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                  ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
                  (int_of_num:num->int)0)} SUBSET
      (t:A->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "{a:A | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}")),4;
  (FINITE:(A->bool)->bool)
  {(x':A) | ~((int_add:int->int->int)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
              ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
              (int_of_num:num->int)0)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_add; GSYM (CONJUNCT2 frag_tybij)]),6;
|miz}));;

let DEST_FRAG_SUB = Miz3_inline.prove
 (`!x y:A frag. dest_frag(frag_sub x y) = \a. dest_frag x a - dest_frag y a`,
  ("@binding:Library/frag.ml:72:4:DEST_FRAG_SUB:0", {miz|!(x:(A)frag) (y:(A)frag).
    (dest_frag:(A)frag->A->int)
    ((frag_sub:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) =
    (\(a:A).
         (int_sub:int->int->int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))) [1]
proof
  let x y be (A)frag;
  (FINITE:(A->bool)->bool)
  ({(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
              (int_of_num:num->int)0)} UNION
   {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
              (int_of_num:num->int)0)}) [2]
    by REWRITE_TAC [FINITE_UNION; frag_tybij; ETA_AX];
  (FINITE:(A->bool)->bool)
  ({(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
              (int_of_num:num->int)0)} UNION
   {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
              (int_of_num:num->int)0)}) /\
  (!(x':A).
       ~((int_sub:int->int->int)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
         (int_of_num:num->int)0)
       ==> ~((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
             (int_of_num:num->int)0) \/
           ~((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A) =
             (int_of_num:num->int)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_SUB_RZERO]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(A->bool)->bool)
     ((((UNION) :(A->bool)->(A->bool)->A->bool)
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(a :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             (((~) :bool->bool)
              ((((=) :int->int->bool)
                (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
               ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
            (a :A)))))))
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(a :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            (((~) :bool->bool)
             ((((=) :int->int->bool)
               (((dest_frag :(A)frag->A->int) (y :(A)frag)) (a :A)))
              ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
           (a :A)))))))))
   ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(x' :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((int_sub :int->int->int)
                (((dest_frag :(A)frag->A->int) (x :(A)frag)) (x' :A)))
               (((dest_frag :(A)frag->A->int) (y :(A)frag)) (x' :A))))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (x' :A)))))))
    ((((UNION) :(A->bool)->(A->bool)->A->bool)
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(a :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            (((~) :bool->bool)
             ((((=) :int->int->bool)
               (((dest_frag :(A)frag->A->int) (x :(A)frag)) (a :A)))
              ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
           (a :A)))))))
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              (((dest_frag :(A)frag->A->int) (y :(A)frag)) (a :A)))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
          (a :A))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION]),3;
  ?(t:A->bool).
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      {(x':A) | ~((int_sub:int->int->int)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                  ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
                  (int_of_num:num->int)0)} SUBSET
      (t:A->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "{a:A | ~(dest_frag x a = &0)} UNION {a | ~(dest_frag y a = &0)}")),4;
  (FINITE:(A->bool)->bool)
  {(x':A) | ~((int_sub:int->int->int)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
              ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
              (int_of_num:num->int)0)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_sub; GSYM (CONJUNCT2 frag_tybij)]),6;
|miz}));;

let FRAG_OF_NONZERO = Miz3_inline.prove
 (`!a:A. ~(frag_of a = frag_0)`,
  ("@binding:Library/frag.ml:81:4:FRAG_OF_NONZERO:0", {miz|!(a:A). ~((frag_of:A->(A)frag) (a:A) = (frag_0:(A)frag)) [1]
proof
  let a be A;
  ~((int_of_num:num->int)1 = (int_of_num:num->int)0) [2]
    by CONV_TAC INT_REDUCE_CONV;
  (dest_frag:(A)frag->A->int) ((frag_of:A->(A)frag) (a:A)) (a:A) =
  (dest_frag:(A)frag->A->int) (frag_0:(A)frag) (a:A)
  ==> (F:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DEST_FRAG_OF; DEST_FRAG_0]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "a:A")))
     (MATCH_MP
        (MESON []
           (parse_term "c = d ==> !a:A. dest_frag c a = dest_frag d a"))))),3;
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
  ("@binding:Library/frag.ml:104:4:FINITE_FRAG_SUPPORT:0", {miz|!(x:(A)frag).
    (FINITE:(A->bool)->bool)
    ((frag_support:(A)frag->A->bool) (x:(A)frag)) [1] by REWRITE_TAC [frag_support; frag_tybij; ETA_AX];
|miz}));;

let FRAG_SUPPORT_0 = Miz3_inline.prove
 (`frag_support frag_0 = {}`,
  ("@binding:Library/frag.ml:108:4:FRAG_SUPPORT_0:0", {miz|(frag_support:(?143441)frag->?143441->bool) (frag_0:(?143441)frag) = {} [1] by REWRITE_TAC [frag_support; DEST_FRAG_0; EMPTY_GSPEC];
|miz}));;

let FRAG_SUPPORT_OF = Miz3_inline.prove
 (`!a:A. frag_support(frag_of a) = {a}`,
  ("@binding:Library/frag.ml:112:4:FRAG_SUPPORT_OF:0", {miz|!(a:A).
    (frag_support:(A)frag->A->bool) ((frag_of:A->(A)frag) (a:A)) =
    {(a:A)} [1]
proof
  !(a:A). {(a':A) | (a':A) = (a:A)} = {(a:A)} [2]
    by REWRITE_TAC [SING_GSPEC];
  !(a:A).
      {(a':A) | ~(if (a':A) = (a:A) then (F:bool) else (T:bool))} =
      {(a:A)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "~(if p then F else T) <=> p")]),2;
  !(a:A).
      {(a':A) | ~(if (a':A) = (a:A)
                  then (int_of_num:num->int)1 = (int_of_num:num->int)0
                  else (int_of_num:num->int)0 = (int_of_num:num->int)0)} =
      {(a:A)} [4] by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),3;
  !(a:A).
      {(a':A) | ~(if (a':A) = (a:A)
                  then ((=):int->int->bool) ((int_of_num:num->int)1)
                  else ((=):int->int->bool) ((int_of_num:num->int)0))
                 ((int_of_num:num->int)0)} =
      {(a:A)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COND_RATOR]),4;
  !(a:A).
      {(a':A) | ~((if (a':A) = (a:A)
                   then (int_of_num:num->int)1
                   else (int_of_num:num->int)0) =
                  (int_of_num:num->int)0)} =
      {(a:A)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COND_RAND]),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; DEST_FRAG_OF]),6;
|miz}));;

let FRAG_SUPPORT_NEG = Miz3_inline.prove
 (`!x:A frag. frag_support(frag_neg x) = frag_support x`,
  ("@binding:Library/frag.ml:120:4:FRAG_SUPPORT_NEG:0", {miz|!(x:(A)frag).
    (frag_support:(A)frag->A->bool)
    ((frag_neg:(A)frag->(A)frag) (x:(A)frag)) =
    (frag_support:(A)frag->A->bool) (x:(A)frag) [1] by REWRITE_TAC [frag_support; DEST_FRAG_NEG; INT_NEG_EQ_0];
|miz}));;

let FRAG_SUPPORT_CMUL = Miz3_inline.prove
 (`!a x:A frag. frag_support(frag_cmul a x) SUBSET frag_support x`,
  ("@binding:Library/frag.ml:124:4:FRAG_SUPPORT_CMUL:0", {miz|!(a:int) (x:(A)frag).
    (frag_support:(A)frag->A->bool)
    ((frag_cmul:int->(A)frag->(A)frag) (a:int) (x:(A)frag)) SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) [1]
proof
  !(a:int) (x:(A)frag).
      {(a':A) | ~((int_mul:int->int->int) (a:int)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (a':A)) =
                  (int_of_num:num->int)0)} SUBSET
      {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
                 (int_of_num:num->int)0)} [2]
    by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; INT_MUL_RZERO];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; DEST_FRAG_CMUL]),2;
|miz}));;

let FRAG_SUPPORT_ADD = Miz3_inline.prove
 (`!x y:A frag. frag_support(frag_add x y) SUBSET
                frag_support x UNION frag_support y`,
  ("@binding:Library/frag.ml:130:4:FRAG_SUPPORT_ADD:0", {miz|!(x:(A)frag) (y:(A)frag).
    (frag_support:(A)frag->A->bool)
    ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) UNION
    (frag_support:(A)frag->A->bool) (y:(A)frag) [1]
proof
  !(x:(A)frag) (y:(A)frag) (x':A).
      ~((int_add:int->int->int)
        ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
        ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
        (int_of_num:num->int)0)
      ==> ~((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
            (int_of_num:num->int)0) \/
          ~((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A) =
            (int_of_num:num->int)0) [2]
    by SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_ADD_LID];
  !(x:(A)frag) (y:(A)frag).
      {(a:A) | ~((int_add:int->int->int)
                 ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                 ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A)) =
                 (int_of_num:num->int)0)} SUBSET
      {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
                 (int_of_num:num->int)0)} UNION
      {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
                 (int_of_num:num->int)0)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; DEST_FRAG_ADD]),3;
|miz}));;

let FRAG_SUPPORT_SUB = Miz3_inline.prove
 (`!x y:A frag. frag_support(frag_sub x y) SUBSET
                frag_support x UNION frag_support y`,
  ("@binding:Library/frag.ml:137:4:FRAG_SUPPORT_SUB:0", {miz|!(x:(A)frag) (y:(A)frag).
    (frag_support:(A)frag->A->bool)
    ((frag_sub:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) UNION
    (frag_support:(A)frag->A->bool) (y:(A)frag) [1]
proof
  !(x:(A)frag) (y:(A)frag) (x':A).
      ~((int_sub:int->int->int)
        ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
        ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A)) =
        (int_of_num:num->int)0)
      ==> ~((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
            (int_of_num:num->int)0) \/
          ~((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A) =
            (int_of_num:num->int)0) [2]
    by SIMP_TAC [GSYM DE_MORGAN_THM; CONTRAPOS_THM; INT_SUB_RZERO];
  !(x:(A)frag) (y:(A)frag).
      {(a:A) | ~((int_sub:int->int->int)
                 ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                 ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A)) =
                 (int_of_num:num->int)0)} SUBSET
      {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
                 (int_of_num:num->int)0)} UNION
      {(a:A) | ~((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A) =
                 (int_of_num:num->int)0)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; IN_UNION]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; DEST_FRAG_SUB]),3;
|miz}));;

let FRAG_SUPPORT_EQ_EMPTY = Miz3_inline.prove
 (`!c:A frag. frag_support c = {} <=> c = frag_0`,
  ("@binding:Library/frag.ml:144:4:FRAG_SUPPORT_EQ_EMPTY:0", {miz|!(c:(A)frag).
    ((frag_support:(A)frag->A->bool) (c:(A)frag) = {}) =
    (c:(A)frag) =
    (frag_0:(A)frag) [1]
proof
  !(c:(A)frag).
      (!(x:A). ~((x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag))) =
      (dest_frag:(A)frag->A->int) (c:(A)frag) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag) [2]
    by REWRITE_TAC [DEST_FRAG_0; FUN_EQ_THM; frag_support; IN_ELIM_THM];
  !(c:(A)frag).
      (!(x:A). ~((x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag))) =
      (c:(A)frag) =
      (frag_0:(A)frag) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MESON [frag_tybij] (parse_term "c = d <=> dest_frag c = dest_frag d")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY]),3;
|miz}));;

let FRAG_OF_EQ = Miz3_inline.prove
 (`!x y:A. frag_of x = frag_of y <=> x = y`,
  ("@binding:Library/frag.ml:150:4:FRAG_OF_EQ:0", {miz|!(x:A) (y:A).
    ((frag_of:A->(A)frag) (x:A) = (frag_of:A->(A)frag) (y:A)) =
    (x:A) =
    (y:A) [1] by MESON_TAC [FRAG_SUPPORT_OF; SET_RULE (parse_term "{x} = {y} <=> x = y")];
|miz}));;

let FRAG_ADD_EQ_0 = Miz3_inline.prove
 (`!c1 c2:A frag.
        DISJOINT (frag_support c1) (frag_support c2) /\
        frag_add c1 c2 = frag_0
        ==> c1 = frag_0 /\ c2 = frag_0`,
  ("@binding:Library/frag.ml:154:4:FRAG_ADD_EQ_0:0", {miz|!(c1:(A)frag) (c2:(A)frag).
    (DISJOINT:(A->bool)->(A->bool)->bool)
    ((frag_support:(A)frag->A->bool) (c1:(A)frag))
    ((frag_support:(A)frag->A->bool) (c2:(A)frag)) /\
    (frag_add:(A)frag->(A)frag->(A)frag) (c1:(A)frag) (c2:(A)frag) =
    (frag_0:(A)frag)
    ==> (c1:(A)frag) = (frag_0:(A)frag) /\
        (c2:(A)frag) = (frag_0:(A)frag) [1]
proof
  let c1 c2 be (A)frag;
  (DISJOINT:(A->bool)->(A->bool)->bool)
  {(a:A) | ~((dest_frag:(A)frag->A->int) (c1:(A)frag) (a:A) =
             (int_of_num:num->int)0)}
  {(a:A) | ~((dest_frag:(A)frag->A->int) (c2:(A)frag) (a:A) =
             (int_of_num:num->int)0)}
  ==> (dest_frag:(A)frag->A->int)
      ((frag_add:(A)frag->(A)frag->(A)frag) (c1:(A)frag) (c2:(A)frag)) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag)
  ==> (dest_frag:(A)frag->A->int) (c1:(A)frag) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag) /\
      (dest_frag:(A)frag->A->int) (c2:(A)frag) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag) [2]
  proof
    assume (DISJOINT:(A->bool)->(A->bool)->bool)
           {(a:A) | ~((dest_frag:(A)frag->A->int) (c1:(A)frag) (a:A) =
                      (int_of_num:num->int)0)}
           {(a:A) | ~((dest_frag:(A)frag->A->int) (c2:(A)frag) (a:A) =
                      (int_of_num:num->int)0)} [3];
    !(x:A).
        (int_add:int->int->int)
        ((dest_frag:(A)frag->A->int) (c1:(A)frag) (x:A))
        ((dest_frag:(A)frag->A->int) (c2:(A)frag) (x:A)) =
        (int_of_num:num->int)0
        ==> (dest_frag:(A)frag->A->int) (c1:(A)frag) (x:A) =
            (int_of_num:num->int)0 /\
            (dest_frag:(A)frag->A->int) (c2:(A)frag) (x:A) =
            (int_of_num:num->int)0 [4]
    proof
      let x be A;
      ~(~((dest_frag:(A)frag->A->int) (c1:(A)frag) (x:A) =
          (int_of_num:num->int)0) /\
        ~((dest_frag:(A)frag->A->int) (c2:(A)frag) (x:A) =
          (int_of_num:num->int)0)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),3;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "~(~(x:int = &0) /\\ ~(y = &0)) ==> x + y = &0 ==> x = &0 /\\ y = &0"))),3,5;
    (!(x:A).
         (int_add:int->int->int)
         ((dest_frag:(A)frag->A->int) (c1:(A)frag) (x:A))
         ((dest_frag:(A)frag->A->int) (c2:(A)frag) (x:A)) =
         (int_of_num:num->int)0)
    ==> (!(x:A).
             (dest_frag:(A)frag->A->int) (c1:(A)frag) (x:A) =
             (int_of_num:num->int)0 /\
             (dest_frag:(A)frag->A->int) (c2:(A)frag) (x:A) =
             (int_of_num:num->int)0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DEST_FRAG_ADD; DEST_FRAG_0; FUN_EQ_THM; AND_FORALL_THM]),3,6;
  (DISJOINT:(A->bool)->(A->bool)->bool)
  {(a:A) | ~((dest_frag:(A)frag->A->int) (c1:(A)frag) (a:A) =
             (int_of_num:num->int)0)}
  {(a:A) | ~((dest_frag:(A)frag->A->int) (c2:(A)frag) (a:A) =
             (int_of_num:num->int)0)} /\
  (dest_frag:(A)frag->A->int)
  ((frag_add:(A)frag->(A)frag->(A)frag) (c1:(A)frag) (c2:(A)frag)) =
  (dest_frag:(A)frag->A->int) (frag_0:(A)frag)
  ==> (dest_frag:(A)frag->A->int) (c1:(A)frag) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag) /\
      (dest_frag:(A)frag->A->int) (c2:(A)frag) =
      (dest_frag:(A)frag->A->int) (frag_0:(A)frag) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; FRAG_EQ]),7;
|miz}));;

let NEUTRAL_FRAG_ADD = Miz3_inline.prove
 (`neutral frag_add :A frag = frag_0`,
  ("@binding:Library/frag.ml:166:4:NEUTRAL_FRAG_ADD:0", {miz|(neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
(frag_add:(A)frag->(A)frag->(A)frag) =
(frag_0:(A)frag) [1] by REWRITE_TAC
  [neutral;
  FRAG_MODULE
    (parse_term
       "(frag_add x y = y <=> x = frag_0) /\\\n    (frag_add y x = y <=> x = frag_0)")];
|miz}));;

let MONOIDAL_FRAG_ADD = Miz3_inline.prove
 (`monoidal frag_add`,
  ("@binding:Library/frag.ml:172:4:MONOIDAL_FRAG_ADD:0", {miz|(monoidal:((?143730)frag->(?143730)frag->(?143730)frag)->bool)
(frag_add:(?143730)frag->(?143730)frag->(?143730)frag) [1]
proof
  (!(x:(?143730)frag) (y:(?143730)frag).
       (frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
       (x:(?143730)frag)
       (y:(?143730)frag) =
       (frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
       (y:(?143730)frag)
       (x:(?143730)frag)) /\
  (!(x:(?143730)frag) (y:(?143730)frag) (z:(?143730)frag).
       (frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
       (x:(?143730)frag)
       ((frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
        (y:(?143730)frag)
       (z:(?143730)frag)) =
       (frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
       ((frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
        (x:(?143730)frag)
       (y:(?143730)frag))
       (z:(?143730)frag)) /\
  (!(x:(?143730)frag).
       (frag_add:(?143730)frag->(?143730)frag->(?143730)frag)
       (frag_0:(?143730)frag)
       (x:(?143730)frag) =
       (x:(?143730)frag)) [2] by CONV_TAC FRAG_MODULE;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [monoidal; NEUTRAL_FRAG_ADD]),2;
|miz}));;

let FRAG_CMUL_SUM = Miz3_inline.prove
 (`!f:B->A frag k a.
        frag_cmul a (iterate frag_add k f) =
        iterate frag_add k (\b. frag_cmul a (f b))`,
  ("@binding:Library/frag.ml:176:4:FRAG_CMUL_SUM:0", {miz|!(f:B->(A)frag) (k:B->bool) (a:int).
    (frag_cmul:int->(A)frag->(A)frag) (a:int)
    ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
     (frag_add:(A)frag->(A)frag->(A)frag)
     (k:B->bool)
    (f:B->(A)frag)) =
    (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
    (frag_add:(A)frag->(A)frag->(A)frag)
    (k:B->bool)
    (\(b:B).
         (frag_cmul:int->(A)frag->(A)frag) (a:int)
         ((f:B->(A)frag) (b:B))) [1]
proof
  !(k:B->bool) (a:int) (f:B->(A)frag).
      (frag_cmul:int->(A)frag->(A)frag) (a:int)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (k:B->bool)
      (f:B->(A)frag)) =
      (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
      (frag_add:(A)frag->(A)frag->(A)frag)
      (k:B->bool)
      (\(b:B).
           (frag_cmul:int->(A)frag->(A)frag) (a:int)
           ((f:B->(A)frag) (b:B))) [2]
  proof
    let k be B->bool;
    let a be int;
    let f be B->(A)frag;
    (a:int) = (int_of_num:num->int)0
    ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:B->bool)
        (f:B->(A)frag)) =
        (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
        (frag_add:(A)frag->(A)frag->(A)frag)
        (k:B->bool)
        (\(b:B).
             (frag_cmul:int->(A)frag->(A)frag) (a:int)
             ((f:B->(A)frag) (b:B))) [3]
    proof
      assume (a:int) = (int_of_num:num->int)0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [INT_MUL_LZERO;
  FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0");
  REWRITE_RULE [NEUTRAL_FRAG_ADD]
    (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD)]),4;
    ~((a:int) = (int_of_num:num->int)0)
    ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:B->bool)
        (f:B->(A)frag)) =
        (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
        (frag_add:(A)frag->(A)frag->(A)frag)
        (k:B->bool)
        (\(b:B).
             (frag_cmul:int->(A)frag->(A)frag) (a:int)
             ((f:B->(A)frag) (b:B))) [5]
    proof
      assume ~((a:int) = (int_of_num:num->int)0) [6];
      ((((==>) :bool->bool->bool)
        ((FINITE :(B->bool)->bool)
         ((GSPEC :(B->bool)->B->bool)
          (\(v :B).
           (((?) :(B->bool)->bool)
            (\(x :B).
             ((((SETSPEC :B->bool->B->bool) (v :B))
               ((((/\) :bool->bool->bool)
                 ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                (((~) :bool->bool)
                 ((((=) :(A)frag->(A)frag->bool)
                   ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
              (x :B))))))))
       ((((=) :(A)frag->(A)frag->bool)
         (((frag_cmul :int->(A)frag->(A)frag) (a :int))
          ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add :(A)frag->(A)frag->(A)frag))
            ((GSPEC :(B->bool)->B->bool)
             (\(v :B).
              (((?) :(B->bool)->bool)
               (\(x :B).
                ((((SETSPEC :B->bool->B->bool) (v :B))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                   (((~) :bool->bool)
                    ((((=) :(A)frag->(A)frag->bool)
                      ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                 (x :B))))))) (f :B->(A)frag))))
        ((((COND :bool->(A)frag->(A)frag->(A)frag) (T :bool))
          ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add :(A)frag->(A)frag->(A)frag))
            ((GSPEC :(B->bool)->B->bool)
             (\(v :B).
              (((?) :(B->bool)->bool)
               (\(x :B).
                ((((SETSPEC :B->bool->B->bool) (v :B))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                   (((~) :bool->bool)
                    ((((=) :(A)frag->(A)frag->bool)
                      ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                 (x :B)))))))
           (\(b :B).
            (((frag_cmul :int->(A)frag->(A)frag) (a :int))
             ((f :B->(A)frag) (b :B)))))) (frag_0 :(A)frag)))) [7]
      proof
        assume (FINITE:(B->bool)->bool)
               {(x:B) | (x:B) IN (k:B->bool) /\
                        ~((f:B->(A)frag) (x:B) = (frag_0:(A)frag))} [8];
        !(x:B) (k:B->bool).
            (frag_cmul:int->(A)frag->(A)frag) (a:int)
            ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:B->bool)
            (f:B->(A)frag)) =
            (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            (k:B->bool)
            (\(b:B).
                 (frag_cmul:int->(A)frag->(A)frag) (a:int)
                 ((f:B->(A)frag) (b:B))) /\
            ~((x:B) IN (k:B->bool)) /\
            (FINITE:(B->bool)->bool) (k:B->bool)
            ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
                ((frag_add:(A)frag->(A)frag->(A)frag)
                 ((f:B->(A)frag) (x:B))
                ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 (k:B->bool)
                (f:B->(A)frag))) =
                (frag_add:(A)frag->(A)frag->(A)frag)
                ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                ((f:B->(A)frag) (x:B)))
                ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 (k:B->bool)
                (\(b:B).
                     (frag_cmul:int->(A)frag->(A)frag) (a:int)
                     ((f:B->(A)frag) (b:B)))) [9]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [FRAG_MODULE
     (parse_term
        "frag_cmul a (frag_add x y) =\n    frag_add (frag_cmul a x) (frag_cmul a y)")]),6;
        (frag_cmul:int->(A)frag->(A)frag) (a:int)
        ((neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
        (frag_add:(A)frag->(A)frag->(A)frag)) =
        (neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
        (frag_add:(A)frag->(A)frag->(A)frag) /\
        (!(x:B) (k:B->bool).
             (frag_cmul:int->(A)frag->(A)frag) (a:int)
             ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (k:B->bool)
             (f:B->(A)frag)) =
             (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:B->bool)
             (\(b:B).
                  (frag_cmul:int->(A)frag->(A)frag) (a:int)
                  ((f:B->(A)frag) (b:B))) /\
             ~((x:B) IN (k:B->bool)) /\
             (FINITE:(B->bool)->bool) (k:B->bool)
             ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
                 ((frag_add:(A)frag->(A)frag->(A)frag)
                  ((f:B->(A)frag) (x:B))
                 ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                  (frag_add:(A)frag->(A)frag->(A)frag)
                  (k:B->bool)
                 (f:B->(A)frag))) =
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                 ((f:B->(A)frag) (x:B)))
                 ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                  (frag_add:(A)frag->(A)frag->(A)frag)
                  (k:B->bool)
                 (\(b:B).
                      (frag_cmul:int->(A)frag->(A)frag) (a:int)
                      ((f:B->(A)frag) (b:B))))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [NEUTRAL_FRAG_ADD; FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,9;
        (frag_cmul:int->(A)frag->(A)frag) (a:int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         {}
        (f:B->(A)frag)) =
        (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
        (frag_add:(A)frag->(A)frag->(A)frag)
        {}
        (\(b:B).
             (frag_cmul:int->(A)frag->(A)frag) (a:int)
             ((f:B->(A)frag) (b:B))) /\
        (!(x:B) (k:B->bool).
             (frag_cmul:int->(A)frag->(A)frag) (a:int)
             ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (k:B->bool)
             (f:B->(A)frag)) =
             (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:B->bool)
             (\(b:B).
                  (frag_cmul:int->(A)frag->(A)frag) (a:int)
                  ((f:B->(A)frag) (b:B))) /\
             ~((x:B) IN (k:B->bool)) /\
             (FINITE:(B->bool)->bool) (k:B->bool)
             ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
                 ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                  (frag_add:(A)frag->(A)frag->(A)frag)
                  ((x:B) INSERT (k:B->bool))
                 (f:B->(A)frag)) =
                 (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 ((x:B) INSERT (k:B->bool))
                 (\(b:B).
                      (frag_cmul:int->(A)frag->(A)frag) (a:int)
                      ((f:B->(A)frag) (b:B)))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),6,10;
        !(k:B->bool).
            (FINITE:(B->bool)->bool) (k:B->bool)
            ==> (frag_cmul:int->(A)frag->(A)frag) (a:int)
                ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 (k:B->bool)
                (f:B->(A)frag)) =
                (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                (k:B->bool)
                (\(b:B).
                     (frag_cmul:int->(A)frag->(A)frag) (a:int)
                     ((f:B->(A)frag) (b:B))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,11;
        ((((==>) :bool->bool->bool)
          ((FINITE :(B->bool)->bool)
           ((GSPEC :(B->bool)->B->bool)
            (\(v :B).
             (((?) :(B->bool)->bool)
              (\(x :B).
               ((((SETSPEC :B->bool->B->bool) (v :B))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                  (((~) :bool->bool)
                   ((((=) :(A)frag->(A)frag->bool)
                     ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                (x :B))))))))
         ((((=) :(A)frag->(A)frag->bool)
           (((frag_cmul :int->(A)frag->(A)frag) (a :int))
            ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
               (frag_add :(A)frag->(A)frag->(A)frag))
              ((GSPEC :(B->bool)->B->bool)
               (\(v :B).
                (((?) :(B->bool)->bool)
                 (\(x :B).
                  ((((SETSPEC :B->bool->B->bool) (v :B))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :B->(B->bool)->bool) (x :B))
                       (k :B->bool)))
                     (((~) :bool->bool)
                      ((((=) :(A)frag->(A)frag->bool)
                        ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                   (x :B))))))) (f :B->(A)frag))))
          ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add :(A)frag->(A)frag->(A)frag))
            ((GSPEC :(B->bool)->B->bool)
             (\(v :B).
              (((?) :(B->bool)->bool)
               (\(x :B).
                ((((SETSPEC :B->bool->B->bool) (v :B))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                   (((~) :bool->bool)
                    ((((=) :(A)frag->(A)frag->bool)
                      ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                 (x :B)))))))
           (\(b :B).
            (((frag_cmul :int->(A)frag->(A)frag) (a :int))
             ((f :B->(A)frag) (b :B))))))) [13] by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC
  ((parse_term "{x | x IN k /\\ ~((f:B->A frag) x = frag_0)}"),
    (parse_term "k:B->bool"))),6,12;
        ((((=) :(A)frag->(A)frag->bool)
          (((frag_cmul :int->(A)frag->(A)frag) (a :int))
           ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
              (frag_add :(A)frag->(A)frag->(A)frag))
             ((GSPEC :(B->bool)->B->bool)
              (\(v :B).
               (((?) :(B->bool)->bool)
                (\(x :B).
                 ((((SETSPEC :B->bool->B->bool) (v :B))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                    (((~) :bool->bool)
                     ((((=) :(A)frag->(A)frag->bool)
                       ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                  (x :B))))))) (f :B->(A)frag))))
         ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add :(A)frag->(A)frag->(A)frag))
           ((GSPEC :(B->bool)->B->bool)
            (\(v :B).
             (((?) :(B->bool)->bool)
              (\(x :B).
               ((((SETSPEC :B->bool->B->bool) (v :B))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                  (((~) :bool->bool)
                   ((((=) :(A)frag->(A)frag->bool)
                     ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                (x :B)))))))
          (\(b :B).
           (((frag_cmul :int->(A)frag->(A)frag) (a :int))
            ((f :B->(A)frag) (b :B)))))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term "FINITE {x | x IN k /\\ ~((f:B->A frag) x = frag_0)}")),6,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,8,14;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((FINITE :(B->bool)->bool)
          ((GSPEC :(B->bool)->B->bool)
           (\(v :B).
            (((?) :(B->bool)->bool)
             (\(x :B).
              ((((SETSPEC :B->bool->B->bool) (v :B))
                ((((/\) :bool->bool->bool)
                  ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                 (((~) :bool->bool)
                  ((((=) :(A)frag->(A)frag->bool)
                    ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
               (x :B)))))))))
       ((((=) :(A)frag->(A)frag->bool)
         (((frag_cmul :int->(A)frag->(A)frag) (a :int))
          (frag_0 :(A)frag)))
        ((((COND :bool->(A)frag->(A)frag->(A)frag) (F :bool))
          ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add :(A)frag->(A)frag->(A)frag))
            ((GSPEC :(B->bool)->B->bool)
             (\(v :B).
              (((?) :(B->bool)->bool)
               (\(x :B).
                ((((SETSPEC :B->bool->B->bool) (v :B))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                   (((~) :bool->bool)
                    ((((=) :(A)frag->(A)frag->bool)
                      ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                 (x :B)))))))
           (\(b :B).
            (((frag_cmul :int->(A)frag->(A)frag) (a :int))
             ((f :B->(A)frag) (b :B)))))) (frag_0 :(A)frag)))) [15]
      proof
        assume ~(FINITE:(B->bool)->bool)
                {(x:B) | (x:B) IN (k:B->bool) /\
                         ~((f:B->(A)frag) (x:B) = (frag_0:(A)frag))} [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FRAG_MODULE (parse_term "frag_cmul a frag_0 = frag_0")]),6,16;
      ((((=) :(A)frag->(A)frag->bool)
        (((frag_cmul :int->(A)frag->(A)frag) (a :int))
         ((((COND :bool->(A)frag->(A)frag->(A)frag)
            ((FINITE :(B->bool)->bool)
             ((GSPEC :(B->bool)->B->bool)
              (\(v :B).
               (((?) :(B->bool)->bool)
                (\(x :B).
                 ((((SETSPEC :B->bool->B->bool) (v :B))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                    (((~) :bool->bool)
                     ((((=) :(A)frag->(A)frag->bool)
                       ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                  (x :B))))))))
           ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
              (frag_add :(A)frag->(A)frag->(A)frag))
             ((GSPEC :(B->bool)->B->bool)
              (\(v :B).
               (((?) :(B->bool)->bool)
                (\(x :B).
                 ((((SETSPEC :B->bool->B->bool) (v :B))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                    (((~) :bool->bool)
                     ((((=) :(A)frag->(A)frag->bool)
                       ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                  (x :B))))))) (f :B->(A)frag))) (frag_0 :(A)frag))))
       ((((COND :bool->(A)frag->(A)frag->(A)frag)
          ((FINITE :(B->bool)->bool)
           ((GSPEC :(B->bool)->B->bool)
            (\(v :B).
             (((?) :(B->bool)->bool)
              (\(x :B).
               ((((SETSPEC :B->bool->B->bool) (v :B))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                  (((~) :bool->bool)
                   ((((=) :(A)frag->(A)frag->bool)
                     ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                (x :B))))))))
         ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add :(A)frag->(A)frag->(A)frag))
           ((GSPEC :(B->bool)->B->bool)
            (\(v :B).
             (((?) :(B->bool)->bool)
              (\(x :B).
               ((((SETSPEC :B->bool->B->bool) (v :B))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :B->(B->bool)->bool) (x :B)) (k :B->bool)))
                  (((~) :bool->bool)
                   ((((=) :(A)frag->(A)frag->bool)
                     ((f :B->(A)frag) (x :B))) (frag_0 :(A)frag)))))
                (x :B)))))))
          (\(b :B).
           (((frag_cmul :int->(A)frag->(A)frag) (a :int))
            ((f :B->(A)frag) (b :B)))))) (frag_0 :(A)frag))) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,15;
      (frag_cmul:int->(A)frag->(A)frag) (a:int)
      (if (FINITE:(B->bool)->bool)
          ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (f:B->(A)frag)
          (k:B->bool))
       then (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (f:B->(A)frag)
            (k:B->bool))
            (f:B->(A)frag)
       else (neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)) =
      (if (FINITE:(B->bool)->bool)
          ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (\(b:B).
                (frag_cmul:int->(A)frag->(A)frag) (a:int)
                ((f:B->(A)frag) (b:B)))
          (k:B->bool))
       then (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (\(b:B).
                  (frag_cmul:int->(A)frag->(A)frag) (a:int)
                  ((f:B->(A)frag) (b:B)))
            (k:B->bool))
            (\(b:B).
                 (frag_cmul:int->(A)frag->(A)frag) (a:int)
                 ((f:B->(A)frag) (b:B)))
       else (neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [support;
  NEUTRAL_FRAG_ADD;
  FRAG_MODULE (parse_term "frag_cmul a c = frag_0 <=> a = &0 \\/ c = frag_0")]),6,17;
      (frag_cmul:int->(A)frag->(A)frag) (a:int)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (k:B->bool)
      (f:B->(A)frag)) =
      (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
      (frag_add:(A)frag->(A)frag->(A)frag)
      (k:B->bool)
      (\(b:B).
           (frag_cmul:int->(A)frag->(A)frag) (a:int)
           ((f:B->(A)frag) (b:B))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),6,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [INT_MUL_LZERO;
  FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0");
  REWRITE_RULE [NEUTRAL_FRAG_ADD]
    (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD)]),6,19;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FRAG_SUPPORT_SUM = Miz3_inline.prove
 (`!f:B->A frag k.
        frag_support(iterate frag_add k f) SUBSET
        UNIONS {frag_support(f i) | i IN k}`,
  ("@binding:Library/frag.ml:198:4:FRAG_SUPPORT_SUM:0", {miz|!(f:B->(A)frag) (k:B->bool).
    (frag_support:(A)frag->A->bool)
    ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
     (frag_add:(A)frag->(A)frag->(A)frag)
     (k:B->bool)
    (f:B->(A)frag)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
    (i:B) IN
    (k:B->bool)} [1]
proof
  !(k:B->bool) (f:B->(A)frag).
      (frag_support:(A)frag->A->bool)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (k:B->bool)
      (f:B->(A)frag)) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) IN
      (k:B->bool)} [2]
  proof
    let k be B->bool;
    let f be B->(A)frag;
    (FINITE:(B->bool)->bool)
    ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
     (frag_add:(A)frag->(A)frag->(A)frag)
     (f:B->(A)frag)
    (k:B->bool))
    ==> (frag_support:(A)frag->A->bool)
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
          (frag_add:(A)frag->(A)frag->(A)frag)
          (f:B->(A)frag)
         (k:B->bool))
        (f:B->(A)frag)) SUBSET
        (UNIONS:((A->bool)->bool)->A->bool)
        {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
        (i:B) IN
        (k:B->bool)} [3]
    proof
      assume (FINITE:(B->bool)->bool)
             ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (f:B->(A)frag)
             (k:B->bool)) [4];
      !(x:B) (k:B->bool).
          (FINITE:(B->bool)->bool) (k:B->bool)
          ==> ~((x:B) IN (k:B->bool))
          ==> (frag_support:(A)frag->A->bool)
              ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag)
               (k:B->bool)
              (f:B->(A)frag)) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool)
              ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
               (\(i:B).
                    (frag_support:(A)frag->A->bool)
                    ((f:B->(A)frag) (i:B)))
              (k:B->bool))
          ==> (frag_support:(A)frag->A->bool)
              ((frag_add:(A)frag->(A)frag->(A)frag)
               ((f:B->(A)frag) (x:B))
              ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag)
               (k:B->bool)
              (f:B->(A)frag))) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool)
              ((frag_support:(A)frag->A->bool) ((f:B->(A)frag) (x:B)) INSERT
               (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
               (\(i:B).
                    (frag_support:(A)frag->A->bool)
                    ((f:B->(A)frag) (i:B)))
               (k:B->bool)) [5]
      proof
        let x be B;
        let k be B->bool;
        assume (FINITE:(B->bool)->bool) (k:B->bool) [6];
        assume ~((x:B) IN (k:B->bool)) [7];
        assume (frag_support:(A)frag->A->bool)
               ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                (k:B->bool)
               (f:B->(A)frag)) SUBSET
               (UNIONS:((A->bool)->bool)->A->bool)
               ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
                (\(i:B).
                     (frag_support:(A)frag->A->bool)
                     ((f:B->(A)frag) (i:B)))
               (k:B->bool)) [8];
        (frag_support:(A)frag->A->bool)
        ((frag_add:(A)frag->(A)frag->(A)frag) ((f:B->(A)frag) (x:B))
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:B->bool)
        (f:B->(A)frag))) SUBSET
        (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (x:B)) UNION
        (frag_support:(A)frag->A->bool)
        ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:B->bool)
        (f:B->(A)frag))
        ==> (frag_support:(A)frag->A->bool)
            ((frag_add:(A)frag->(A)frag->(A)frag)
             ((f:B->(A)frag) (x:B))
            ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:B->bool)
            (f:B->(A)frag))) SUBSET
            (UNIONS:((A->bool)->bool)->A->bool)
            ((frag_support:(A)frag->A->bool) ((f:B->(A)frag) (x:B)) INSERT
             (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
             (\(i:B).
                  (frag_support:(A)frag->A->bool)
                  ((f:B->(A)frag) (i:B)))
             (k:B->bool)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),8,7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_ADD)) lhand) snd)),8,7,6,9;
      !(x:B) (k:B->bool).
          (frag_support:(A)frag->A->bool)
          ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (k:B->bool)
          (f:B->(A)frag)) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool)
          ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
           (\(i:B).
                (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
          (k:B->bool)) /\
          ~((x:B) IN (k:B->bool)) /\
          (FINITE:(B->bool)->bool) (k:B->bool)
          ==> (frag_support:(A)frag->A->bool)
              ((frag_add:(A)frag->(A)frag->(A)frag)
               ((f:B->(A)frag) (x:B))
              ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag)
               (k:B->bool)
              (f:B->(A)frag))) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool)
              ((frag_support:(A)frag->A->bool) ((f:B->(A)frag) (x:B)) INSERT
               (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
               (\(i:B).
                    (frag_support:(A)frag->A->bool)
                    ((f:B->(A)frag) (i:B)))
               (k:B->bool)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),5;
      (frag_support:(A)frag->A->bool) (frag_0:(A)frag) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) {} /\
      (!(x:B) (k:B->bool).
           (frag_support:(A)frag->A->bool)
           ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            (k:B->bool)
           (f:B->(A)frag)) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool)
           ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
            (\(i:B).
                 (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
           (k:B->bool)) /\
           ~((x:B) IN (k:B->bool)) /\
           (FINITE:(B->bool)->bool) (k:B->bool)
           ==> (frag_support:(A)frag->A->bool)
               ((frag_add:(A)frag->(A)frag->(A)frag)
                ((f:B->(A)frag) (x:B))
               ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                (k:B->bool)
               (f:B->(A)frag))) SUBSET
               (UNIONS:((A->bool)->bool)->A->bool)
               ((frag_support:(A)frag->A->bool) ((f:B->(A)frag) (x:B)) INSERT
                (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
                (\(i:B).
                     (frag_support:(A)frag->A->bool)
                     ((f:B->(A)frag) (i:B)))
                (k:B->bool))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET]),10;
      (frag_support:(A)frag->A->bool)
      ((neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
      (frag_add:(A)frag->(A)frag->(A)frag)) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) IN
      {}} /\
      (!(x:B) (k:B->bool).
           (frag_support:(A)frag->A->bool)
           ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            (k:B->bool)
           (f:B->(A)frag)) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool)
           {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
           (i:B) IN
           (k:B->bool)} /\
           ~((x:B) IN (k:B->bool)) /\
           (FINITE:(B->bool)->bool) (k:B->bool)
           ==> (frag_support:(A)frag->A->bool)
               ((frag_add:(A)frag->(A)frag->(A)frag)
                ((f:B->(A)frag) (x:B))
               ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                (k:B->bool)
               (f:B->(A)frag))) SUBSET
               (UNIONS:((A->bool)->bool)->A->bool)
               {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
               (i:B) IN
               (x:B) INSERT (k:B->bool)}) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIMPLE_IMAGE; IMAGE_CLAUSES; NEUTRAL_FRAG_ADD]),11;
      (frag_support:(A)frag->A->bool)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       {}
      (f:B->(A)frag)) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) IN
      {}} /\
      (!(x:B) (k:B->bool).
           (frag_support:(A)frag->A->bool)
           ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
            (frag_add:(A)frag->(A)frag->(A)frag)
            (k:B->bool)
           (f:B->(A)frag)) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool)
           {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
           (i:B) IN
           (k:B->bool)} /\
           ~((x:B) IN (k:B->bool)) /\
           (FINITE:(B->bool)->bool) (k:B->bool)
           ==> (frag_support:(A)frag->A->bool)
               ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                ((x:B) INSERT (k:B->bool))
               (f:B->(A)frag)) SUBSET
               (UNIONS:((A->bool)->bool)->A->bool)
               {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
               (i:B) IN
               (x:B) INSERT (k:B->bool)}) [13]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),12;
      !(k:B->bool).
          (FINITE:(B->bool)->bool) (k:B->bool)
          ==> (frag_support:(A)frag->A->bool)
              ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag)
               (k:B->bool)
              (f:B->(A)frag)) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool)
              {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
              (i:B) IN
              (k:B->bool)} [14]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),13;
      (FINITE:(B->bool)->bool)
      ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (f:B->(A)frag)
      (k:B->bool))
      ==> (frag_support:(A)frag->A->bool)
          ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
           (frag_add:(A)frag->(A)frag->(A)frag)
           ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
            (frag_add:(A)frag->(A)frag->(A)frag)
            (f:B->(A)frag)
           (k:B->bool))
          (f:B->(A)frag)) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool)
          {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
          (i:B) | (i:B) IN
                  (support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
                  (frag_add:(A)frag->(A)frag->(A)frag)
                  (f:B->(A)frag)
                  (k:B->bool)} [15]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "support frag_add (f:B->A frag) k"), (parse_term "k:B->bool"))),14;
      (frag_support:(A)frag->A->bool)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
        (frag_add:(A)frag->(A)frag->(A)frag)
        (f:B->(A)frag)
       (k:B->bool))
      (f:B->(A)frag)) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) | (i:B) IN
              (support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (f:B->(A)frag)
              (k:B->bool)} [16]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,15;
      (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
      (\(i:B). (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
      ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (f:B->(A)frag)
      (k:B->bool)) SUBSET
      (IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
      (\(i:B). (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
      (k:B->bool) [17]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUPPORT_SUBSET; IMAGE_SUBSET]),4;
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
       (\(i:B). (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
      ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
       (frag_add:(A)frag->(A)frag->(A)frag)
       (f:B->(A)frag)
      (k:B->bool))) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
       (\(i:B). (frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)))
      (k:B->bool)) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUBSET_UNIONS),4,17;
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) | (i:B) IN
              (support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (f:B->(A)frag)
              (k:B->bool)} SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) IN
      (k:B->bool)} [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),4,18;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(A->bool)->(A->bool)->bool)
          ((frag_support :(A)frag->A->bool)
           ((((iterate :((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
              (frag_add :(A)frag->(A)frag->(A)frag))
             ((((support :((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
                (frag_add :(A)frag->(A)frag->(A)frag)) (f :B->(A)frag))
              (k :B->bool))) (f :B->(A)frag))))
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(B->bool)->bool)
             (\(i :B).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((IN) :B->(B->bool)->bool) (i :B))
                 ((((support :((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
                    (frag_add :(A)frag->(A)frag->(A)frag))
                   (f :B->(A)frag)) (k :B->bool))))
               ((frag_support :(A)frag->A->bool)
                ((f :B->(A)frag) (i :B)))))))))))
       ((((SUBSET) :(A->bool)->(A->bool)->bool)
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(B->bool)->bool)
             (\(i :B).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((IN) :B->(B->bool)->bool) (i :B))
                 ((((support :((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
                    (frag_add :(A)frag->(A)frag->(A)frag))
                   (f :B->(A)frag)) (k :B->bool))))
               ((frag_support :(A)frag->A->bool)
                ((f :B->(A)frag) (i :B))))))))))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(B->bool)->bool)
            (\(i :B).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((IN) :B->(B->bool)->bool) (i :B)) (k :B->bool)))
              ((frag_support :(A)frag->A->bool)
               ((f :B->(A)frag) (i :B))))))))))) [20]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,16,19;
      (frag_support:(A)frag->A->bool)
      ((iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
        (frag_add:(A)frag->(A)frag->(A)frag)
        (f:B->(A)frag)
       (k:B->bool))
      (f:B->(A)frag)) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool)
      {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
      (i:B) IN
      (k:B->bool)} [21]
        by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term
     "UNIONS {frag_support (f i) |i| i IN support frag_add (f:B->A frag) k}")),4,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET]),4,21;
    ~(FINITE:(B->bool)->bool)
     ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
      (frag_add:(A)frag->(A)frag->(A)frag)
      (f:B->(A)frag)
     (k:B->bool))
    ==> (frag_support:(A)frag->A->bool) (frag_0:(A)frag) SUBSET
        (UNIONS:((A->bool)->bool)->A->bool)
        {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
        (i:B) IN
        (k:B->bool)} [22]
    proof
      assume ~(FINITE:(B->bool)->bool)
              ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
               (frag_add:(A)frag->(A)frag->(A)frag)
               (f:B->(A)frag)
              (k:B->bool)) [23];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET]),23;
    (frag_support:(A)frag->A->bool)
    (if (FINITE:(B->bool)->bool)
        ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (f:B->(A)frag)
        (k:B->bool))
     then (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)
          ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (f:B->(A)frag)
          (k:B->bool))
          (f:B->(A)frag)
     else (frag_0:(A)frag)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
    (i:B) IN
    (k:B->bool)} [24] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,22;
    (frag_support:(A)frag->A->bool)
    (if (FINITE:(B->bool)->bool)
        ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (f:B->(A)frag)
        (k:B->bool))
     then (iterate:((A)frag->(A)frag->(A)frag)->(B->bool)->(B->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)
          ((support:((A)frag->(A)frag->(A)frag)->(B->(A)frag)->(B->bool)->B->bool)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (f:B->(A)frag)
          (k:B->bool))
          (f:B->(A)frag)
     else (neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool) ((f:B->(A)frag) (i:B)) | 
    (i:B) IN
    (k:B->bool)} [25]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEUTRAL_FRAG_ADD]),24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),25;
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
  ("@binding:Library/frag.ml:225:4:FRAG_EXTEND:0", {miz|!(f:A->(B)frag) (x:(A)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (x:(A)frag) =
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))) [1]
proof
  !(x:(A)frag) (f:A->(B)frag).
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag) =
      (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
      (frag_add:(B)frag->(B)frag->(B)frag)
      (:A)
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A))) [2]
  proof
    let x be (A)frag;
    let f be A->(B)frag;
    !(x':A).
        (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
        (int_of_num:num->int)0
        ==> (frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)0)
            ((f:A->(B)frag) (x':A)) =
            (frag_0:(B)frag) [3]
    proof
      let x' be A;
      assume (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
             (int_of_num:num->int)0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (CONV_TAC FRAG_MODULE),4;
    !(x':A).
        (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
        (int_of_num:num->int)0
        ==> (frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)0)
            ((f:A->(B)frag) (x':A)) =
            (frag_0:(B)frag) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                ((f:A->(B)frag) (x':A)) =
                (frag_0:(B)frag))} SUBSET
    {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
               (int_of_num:num->int)0)} [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM]),5;
    (support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A)))
    (:A) SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_FRAG_ADD; frag_support; IN_UNIV]),6;
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    ((frag_support:(A)frag->A->bool) (x:(A)frag))
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))) =
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_UNIV MONOIDAL_FRAG_ADD)),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FRAG_EXTEND_0 = Miz3_inline.prove
 (`!f:A->B frag. frag_extend f frag_0 = frag_0`,
  ("@binding:Library/frag.ml:235:4:FRAG_EXTEND_0:0", {miz|!(f:A->(B)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (frag_0:(A)frag) =
    (frag_0:(B)frag) [1]
proof
  (neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag) =
  (frag_0:(B)frag) [2] by REWRITE_TAC [NEUTRAL_FRAG_ADD];
  !(f:A->(B)frag).
      (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
      (frag_add:(B)frag->(B)frag->(B)frag)
      {}
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (frag_0:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A))) =
      (frag_0:(B)frag) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend; FRAG_SUPPORT_0]),3;
|miz}));;

let FRAG_EXTEND_OF = Miz3_inline.prove
 (`!f:A->B frag a. frag_extend f (frag_of a) = f a`,
  ("@binding:Library/frag.ml:241:4:FRAG_EXTEND_OF:0", {miz|!(f:A->(B)frag) (a:A).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_of:A->(A)frag) (a:A)) =
    (f:A->(B)frag) (a:A) [1]
proof
  !(f:A->(B)frag) (a:A).
      (frag_add:(B)frag->(B)frag->(B)frag)
      ((frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)1)
      ((f:A->(B)frag) (a:A)))
      (frag_0:(B)frag) =
      (f:A->(B)frag) (a:A) [2] by CONV_TAC FRAG_MODULE;
  !(f:A->(B)frag) (a:A).
      (if (a:A) IN {}
       then (neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
            (frag_add:(B)frag->(B)frag->(B)frag)
       else (frag_add:(B)frag->(B)frag->(B)frag)
            ((frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) ((frag_of:A->(A)frag) (a:A))
             (a:A))
            ((f:A->(B)frag) (a:A)))
            ((neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
            (frag_add:(B)frag->(B)frag->(B)frag))) =
      (f:A->(B)frag) (a:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; NEUTRAL_FRAG_ADD; DEST_FRAG_OF]),2;
  !(f:A->(B)frag) (a:A).
      (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
      (frag_add:(B)frag->(B)frag->(B)frag)
      {(a:A)}
      (\(a':A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) ((frag_of:A->(A)frag) (a:A))
           (a':A))
           ((f:A->(B)frag) (a':A))) =
      (f:A->(B)frag) (a:A) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_EMPTY]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend; FRAG_SUPPORT_OF]),4;
|miz}));;

let FRAG_EXTEND_CMUL = Miz3_inline.prove
 (`!f:A->B frag c x.
        frag_extend f (frag_cmul c x) = frag_cmul c (frag_extend f x)`,
  ("@binding:Library/frag.ml:248:4:FRAG_EXTEND_CMUL:0", {miz|!(f:A->(B)frag) (c:int) (x:(A)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
    (frag_cmul:int->(B)frag->(B)frag) (c:int)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (x:(A)frag)) [1]
proof
  !(c:int) (f:A->(B)frag) (x:(A)frag).
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
      (frag_cmul:int->(B)frag->(B)frag) (c:int)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag)) [2]
  proof
    let c be int;
    let f be A->(B)frag;
    let x be (A)frag;
    (c:int) = (int_of_num:num->int)0
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
        (frag_cmul:int->(B)frag->(B)frag) (c:int)
        ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        (x:(A)frag)) [3]
    proof
      assume (c:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0"); FRAG_EXTEND_0]),4;
    ~((c:int) = (int_of_num:num->int)0)
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
        (frag_cmul:int->(B)frag->(B)frag) (c:int)
        ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        (x:(A)frag)) [5]
    proof
      assume ~((c:int) = (int_of_num:num->int)0) [6];
      (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
      (frag_add:(B)frag->(B)frag->(B)frag)
      {(a:A) | ~((int_mul:int->int->int) (c:int)
                 ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A)) =
                 (int_of_num:num->int)0)}
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((int_mul:int->int->int) (c:int)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A)))
           ((f:A->(B)frag) (a:A))) =
      (frag_cmul:int->(B)frag->(B)frag) (c:int)
      ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
       (frag_add:(B)frag->(B)frag->(B)frag)
       {(a:A) | ~((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) =
                  (int_of_num:num->int)0)}
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))) [7] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_ENTIRE;
  FRAG_CMUL_SUM;
  FRAG_MODULE
    (parse_term "frag_cmul (a * b) c = frag_cmul a (frag_cmul b c)")]),6;
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      ((frag_cmul:int->(A)frag->(A)frag) (c:int) (x:(A)frag)) =
      (frag_cmul:int->(B)frag->(B)frag) (c:int)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [frag_extend; frag_support; DEST_FRAG_CMUL]),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0"); FRAG_EXTEND_0]),6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c:int = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FRAG_EXTEND_NEG = Miz3_inline.prove
 (`!f:A->B frag x.
        frag_extend f (frag_neg x) = frag_neg(frag_extend f x)`,
  ("@binding:Library/frag.ml:257:4:FRAG_EXTEND_NEG:0", {miz|!(f:A->(B)frag) (x:(A)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_neg:(A)frag->(A)frag) (x:(A)frag)) =
    (frag_neg:(B)frag->(B)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (x:(A)frag)) [1]
proof
  !(f:A->(B)frag) (x:(A)frag).
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      ((frag_cmul:int->(A)frag->(A)frag)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      (x:(A)frag)) =
      (frag_cmul:int->(B)frag->(B)frag)
      ((int_neg:int->int) ((int_of_num:num->int)1))
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag)) [2] by REWRITE_TAC [FRAG_EXTEND_CMUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_MODULE (parse_term "frag_neg x = frag_cmul (-- &1) x")]),2;
|miz}));;

let FRAG_EXTEND_ADD = Miz3_inline.prove
 (`!f:A->B frag x y.
        frag_extend f (frag_add x y) =
        frag_add (frag_extend f x) (frag_extend f y)`,
  ("@binding:Library/frag.ml:263:4:FRAG_EXTEND_ADD:0", {miz|!(f:A->(B)frag) (x:(A)frag) (y:(A)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) =
    (frag_add:(B)frag->(B)frag->(B)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (x:(A)frag))
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (y:(A)frag)) [1]
proof
  !(x:(A)frag) (y:(A)frag) (f:A->(B)frag).
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) =
      (frag_add:(B)frag->(B)frag->(B)frag)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag))
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (y:(A)frag)) [2]
  proof
    let x y be (A)frag;
    let f be A->(B)frag;
    !(x':A).
        (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
        (int_of_num:num->int)0
        ==> (frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)0)
            ((f:A->(B)frag) (x':A)) =
            (frag_0:(B)frag) [3]
    proof
      let x' be A;
      assume (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
             (int_of_num:num->int)0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (CONV_TAC FRAG_MODULE),4;
    !(x':A).
        (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
        (int_of_num:num->int)0
        ==> (frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)0)
            ((f:A->(B)frag) (x':A)) =
            (frag_0:(B)frag) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                ((f:A->(B)frag) (x':A)) =
                (frag_0:(B)frag))} SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; frag_support]),5;
    (FINITE:(A->bool)->bool)
    ((frag_support:(A)frag->A->bool) (x:(A)frag)) /\
    {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                ((f:A->(B)frag) (x':A)) =
                (frag_0:(B)frag))} SUBSET
    (frag_support:(A)frag->A->bool) (x:(A)frag) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_FRAG_SUPPORT]),6;
    ?(t:A->bool).
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                    ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                    ((f:A->(B)frag) (x':A)) =
                    (frag_0:(B)frag))} SUBSET
        (t:A->bool) [8]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "frag_support (x:A frag)")),7;
    (FINITE:(A->bool)->bool)
    {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                ((f:A->(B)frag) (x':A)) =
                (frag_0:(B)frag))} [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),8;
    !(x:A).
        (dest_frag:(A)frag->A->int) (y:(A)frag) (x:A) =
        (int_of_num:num->int)0
        ==> (frag_cmul:int->(B)frag->(B)frag) ((int_of_num:num->int)0)
            ((f:A->(B)frag) (x:A)) =
            (frag_0:(B)frag) [10]
    proof
      let x be A;
      assume (dest_frag:(A)frag->A->int) (y:(A)frag) (x:A) =
             (int_of_num:num->int)0 [11];
    qed by MIZ3_HOL_CONTEXT [""] (CONV_TAC FRAG_MODULE),11;
    {(x:A) | ~((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (y:(A)frag) (x:A))
               ((f:A->(B)frag) (x:A)) =
               (frag_0:(B)frag))} SUBSET
    (frag_support:(A)frag->A->bool) (y:(A)frag) [12]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; frag_support]),10;
    (FINITE:(A->bool)->bool)
    ((frag_support:(A)frag->A->bool) (y:(A)frag)) /\
    {(x:A) | ~((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (y:(A)frag) (x:A))
               ((f:A->(B)frag) (x:A)) =
               (frag_0:(B)frag))} SUBSET
    (frag_support:(A)frag->A->bool) (y:(A)frag) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_FRAG_SUPPORT]),12;
    ?(t:A->bool).
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        {(x:A) | ~((frag_cmul:int->(B)frag->(B)frag)
                   ((dest_frag:(A)frag->A->int) (y:(A)frag) (x:A))
                   ((f:A->(B)frag) (x:A)) =
                   (frag_0:(B)frag))} SUBSET
        (t:A->bool) [14]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "frag_support (y:A frag)")),13;
    (FINITE:(A->bool)->bool)
    {(x:A) | ~((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (y:(A)frag) (x:A))
               ((f:A->(B)frag) (x:A)) =
               (frag_0:(B)frag))} [15]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),14;
    (FINITE:(A->bool)->bool)
    {(x':A) | ~((frag_cmul:int->(B)frag->(B)frag)
                ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                ((f:A->(B)frag) (x':A)) =
                (frag_0:(B)frag))} /\
    (FINITE:(A->bool)->bool)
    {(x:A) | ~((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (y:(A)frag) (x:A))
               ((f:A->(B)frag) (x:A)) =
               (frag_0:(B)frag))} [16]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),9,15;
    (FINITE:(A->bool)->bool)
    ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (\(a:A).
          (frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
          ((f:A->(B)frag) (a:A)))
    (:A)) /\
    (FINITE:(A->bool)->bool)
    ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (\(a:A).
          (frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
          ((f:A->(B)frag) (a:A)))
    (:A)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_FRAG_ADD; IN_UNIV]),16;
    !(x':A).
        (frag_cmul:int->(B)frag->(B)frag)
        ((dest_frag:(A)frag->A->int)
         ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag))
        (x':A))
        ((f:A->(B)frag) (x':A)) =
        (frag_add:(B)frag->(B)frag->(B)frag)
        ((frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
        ((f:A->(B)frag) (x':A)))
        ((frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A))
        ((f:A->(B)frag) (x':A))) [18] from CONV_TAC FRAG_MODULE;
    !(x':A).
        (x':A) IN (:A)
        ==> (\(a:A).
                 (frag_cmul:int->(B)frag->(B)frag)
                 ((dest_frag:(A)frag->A->int)
                  ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
                  (y:(A)frag))
                 (a:A))
                 ((f:A->(B)frag) (a:A)))
            (x':A) =
            (\(x':A).
                 (frag_add:(B)frag->(B)frag->(B)frag)
                 ((frag_cmul:int->(B)frag->(B)frag)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
                 ((f:A->(B)frag) (x':A)))
                 ((frag_cmul:int->(B)frag->(B)frag)
                  ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A))
                 ((f:A->(B)frag) (x':A))))
            (x':A) [19]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV])),18;
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int)
          ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
          (y:(A)frag))
         (a:A))
         ((f:A->(B)frag) (a:A))) =
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(x':A).
         (frag_add:(B)frag->(B)frag->(B)frag)
         ((frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
         ((f:A->(B)frag) (x':A)))
         ((frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A))
         ((f:A->(B)frag) (x':A)))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD)),19;
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(x':A).
         (frag_add:(B)frag->(B)frag->(B)frag)
         ((frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
         ((f:A->(B)frag) (x':A)))
         ((frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A))
         ((f:A->(B)frag) (x':A)))) =
    (frag_add:(B)frag->(B)frag->(B)frag)
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))))
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))))
    ==> (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
        (frag_add:(B)frag->(B)frag->(B)frag)
        (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int)
              ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
              (y:(A)frag))
             (a:A))
             ((f:A->(B)frag) (a:A))) =
        (frag_add:(B)frag->(B)frag->(B)frag)
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A))))
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A)))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),20;
    ((FINITE:(A->bool)->bool)
     ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
      (frag_add:(B)frag->(B)frag->(B)frag)
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (:A)) /\
     (FINITE:(A->bool)->bool)
     ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
      (frag_add:(B)frag->(B)frag->(B)frag)
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (:A))
     ==> (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
         (\(x':A).
              (frag_add:(B)frag->(B)frag->(B)frag)
              ((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
              ((f:A->(B)frag) (x':A)))
              ((frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (y:(A)frag) (x':A))
              ((f:A->(B)frag) (x':A)))) =
         (frag_add:(B)frag->(B)frag->(B)frag)
         ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag)
          (:A)
         (\(a:A).
              (frag_cmul:int->(B)frag->(B)frag)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
              ((f:A->(B)frag) (a:A))))
         ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag)
          (:A)
         (\(a:A).
              (frag_cmul:int->(B)frag->(B)frag)
              ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
              ((f:A->(B)frag) (a:A)))))
    ==> (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
        (frag_add:(B)frag->(B)frag->(B)frag)
        (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int)
              ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
              (y:(A)frag))
             (a:A))
             ((f:A->(B)frag) (a:A))) =
        (frag_add:(B)frag->(B)frag->(B)frag)
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A))))
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A)))) [22]
      by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),17,21;
    ((FINITE:(A->bool)->bool)
     ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
      (frag_add:(B)frag->(B)frag->(B)frag)
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (:A)) /\
     (FINITE:(A->bool)->bool)
     ((support:((B)frag->(B)frag->(B)frag)->(A->(B)frag)->(A->bool)->A->bool)
      (frag_add:(B)frag->(B)frag->(B)frag)
      (\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (:A))
     ==> (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
         (\(x':A).
              (frag_add:(B)frag->(B)frag->(B)frag)
              ((\(a:A).
                    (frag_cmul:int->(B)frag->(B)frag)
                    ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                    ((f:A->(B)frag) (a:A)))
              (x':A))
              ((\(a:A).
                    (frag_cmul:int->(B)frag->(B)frag)
                    ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
                    ((f:A->(B)frag) (a:A)))
              (x':A))) =
         (frag_add:(B)frag->(B)frag->(B)frag)
         ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag)
          (:A)
         (\(a:A).
              (frag_cmul:int->(B)frag->(B)frag)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
              ((f:A->(B)frag) (a:A))))
         ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag)
          (:A)
         (\(a:A).
              (frag_cmul:int->(B)frag->(B)frag)
              ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
              ((f:A->(B)frag) (a:A)))))
    ==> (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
        (frag_add:(B)frag->(B)frag->(B)frag)
        (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int)
              ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
              (y:(A)frag))
             (a:A))
             ((f:A->(B)frag) (a:A))) =
        (frag_add:(B)frag->(B)frag->(B)frag)
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A))))
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (:A)
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A)))) [23]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),22;
    (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int)
          ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
          (y:(A)frag))
         (a:A))
         ((f:A->(B)frag) (a:A))) =
    (frag_add:(B)frag->(B)frag->(B)frag)
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A))))
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     (:A)
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (y:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A)))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) rand rand)
              (MATCH_MP ITERATE_OP_GEN MONOIDAL_FRAG_ADD))) rand) snd)),23;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_EXTEND]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FRAG_EXTEND_SUB = Miz3_inline.prove
 (`!f:A->B frag x y.
        frag_extend f (frag_sub x y) =
        frag_sub (frag_extend f x) (frag_extend f y)`,
  ("@binding:Library/frag.ml:282:4:FRAG_EXTEND_SUB:0", {miz|!(f:A->(B)frag) (x:(A)frag) (y:(A)frag).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_sub:(A)frag->(A)frag->(A)frag) (x:(A)frag) (y:(A)frag)) =
    (frag_sub:(B)frag->(B)frag->(B)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (x:(A)frag))
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (y:(A)frag)) [1]
proof
  !(f:A->(B)frag) (x:(A)frag) (y:(A)frag).
      (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      ((frag_add:(A)frag->(A)frag->(A)frag) (x:(A)frag)
      ((frag_cmul:int->(A)frag->(A)frag)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      (y:(A)frag))) =
      (frag_add:(B)frag->(B)frag->(B)frag)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (x:(A)frag))
      ((frag_cmul:int->(B)frag->(B)frag)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (y:(A)frag))) [2]
    by REWRITE_TAC [FRAG_EXTEND_CMUL; FRAG_EXTEND_ADD];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FRAG_MODULE (parse_term "frag_sub x y = frag_add x (frag_cmul (-- &1) y)")]),2;
|miz}));;

let FRAG_EXTEND_SUM = Miz3_inline.prove
 (`!f:A->B frag g k:C->bool.
        FINITE k
        ==> frag_extend f (iterate frag_add k g) =
            iterate frag_add k (frag_extend f o g)`,
  ("@binding:Library/frag.ml:290:4:FRAG_EXTEND_SUM:0", {miz|!(f:A->(B)frag) (g:C->(A)frag) (k:C->bool).
    (FINITE:(C->bool)->bool) (k:C->bool)
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:C->bool)
        (g:C->(A)frag)) =
        (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
        (frag_add:(B)frag->(B)frag->(B)frag)
        (k:C->bool)
        ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
         (g:C->(A)frag)) [1]
proof
  let f be A->(B)frag;
  !(g:C->(A)frag) (k:C->bool).
      (FINITE:(C->bool)->bool) (k:C->bool)
      ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
          ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (k:C->bool)
          (g:C->(A)frag)) =
          (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag)
          (k:C->bool)
          ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
           (g:C->(A)frag)) [2]
  proof
    let g be C->(A)frag;
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
    (frag_add:(A)frag->(A)frag->(A)frag)) =
    (neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag) /\
    (!(x:C) (k:C->bool).
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
    (frag_add:(A)frag->(A)frag->(A)frag)
    (k:C->bool)
    (g:C->(A)frag)) =
    (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (k:C->bool)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
    (g:C->(A)frag)) /\
    ~((x:C) IN (k:C->bool)) /\
    (FINITE:(C->bool)->bool) (k:C->bool)
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((frag_add:(A)frag->(A)frag->(A)frag) ((g:C->(A)frag) (x:C))
    ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
    (frag_add:(A)frag->(A)frag->(A)frag)
    (k:C->bool)
    (g:C->(A)frag))) =
    (frag_add:(B)frag->(B)frag->(B)frag)
    (((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
     (g:C->(A)frag))
    (x:C))
    ((iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    (k:C->bool)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
    (g:C->(A)frag)))) [3]
      by SIMP_TAC [NEUTRAL_FRAG_ADD; FRAG_EXTEND_0; FRAG_EXTEND_ADD; o_THM];
    (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
     (frag_add:(A)frag->(A)frag->(A)frag)
     {}
    (g:C->(A)frag)) =
    (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
    (frag_add:(B)frag->(B)frag->(B)frag)
    {}
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
     (g:C->(A)frag)) /\
    (!(x:C) (k:C->bool).
         (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
         ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)
          (k:C->bool)
         (g:C->(A)frag)) =
         (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         (k:C->bool)
         ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag) o
          (g:C->(A)frag)) /\
         ~((x:C) IN (k:C->bool)) /\
         (FINITE:(C->bool)->bool) (k:C->bool)
         ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag)
             (f:A->(B)frag)
             ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
              (frag_add:(A)frag->(A)frag->(A)frag)
              ((x:C) INSERT (k:C->bool))
             (g:C->(A)frag)) =
             (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
             (frag_add:(B)frag->(B)frag->(B)frag)
             ((x:C) INSERT (k:C->bool))
             ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
              (f:A->(B)frag) o
              (g:C->(A)frag))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),3;
    !(k:C->bool).
        (FINITE:(C->bool)->bool) (k:C->bool)
        ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
            ((iterate:((A)frag->(A)frag->(A)frag)->(C->bool)->(C->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:C->bool)
            (g:C->(A)frag)) =
            (iterate:((B)frag->(B)frag->(B)frag)->(C->bool)->(C->(B)frag)->(B)frag)
            (frag_add:(B)frag->(B)frag->(B)frag)
            (k:C->bool)
            ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
             (f:A->(B)frag) o
             (g:C->(A)frag)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let FRAG_EXTEND_EQ = Miz3_inline.prove
 (`!(g:A->B frag) h c.
        (!f. f IN frag_support c ==> g f = h f)
        ==> frag_extend g c = frag_extend h c`,
  ("@binding:Library/frag.ml:300:4:FRAG_EXTEND_EQ:0", {miz|!(g:A->(B)frag) (h:A->(B)frag) (c:(A)frag).
    (!(f:A).
         (f:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
         ==> (g:A->(B)frag) (f:A) = (h:A->(B)frag) (f:A))
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (g:A->(B)frag)
        (c:(A)frag) =
        (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (h:A->(B)frag)
        (c:(A)frag) [1]
proof
  let g h be A->(B)frag;
  let c be (A)frag;
  assume !(f:A).
             (f:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
             ==> (g:A->(B)frag) (f:A) = (h:A->(B)frag) (f:A) [2];
  !(x:A).
      (x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
      ==> (\(a:A).
               (frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
               ((g:A->(B)frag) (a:A)))
          (x:A) =
          (\(a:A).
               (frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
               ((h:A->(B)frag) (a:A)))
          (x:A) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [])),2;
  (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag)
  ((frag_support:(A)frag->A->bool) (c:(A)frag))
  (\(a:A).
       (frag_cmul:int->(B)frag->(B)frag)
       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
       ((g:A->(B)frag) (a:A))) =
  (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag)
  ((frag_support:(A)frag->A->bool) (c:(A)frag))
  (\(a:A).
       (frag_cmul:int->(B)frag->(B)frag)
       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
       ((h:A->(B)frag) (a:A))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD)),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [frag_extend]),2,4;
|miz}));;

let FRAG_EXTEND_EQ_0 = Miz3_inline.prove
 (`!(f:A->B frag) c.
        (!a. a IN frag_support c ==> f a = frag_0)
        ==> frag_extend f c = frag_0`,
  ("@binding:Library/frag.ml:308:4:FRAG_EXTEND_EQ_0:0", {miz|!(f:A->(B)frag) (c:(A)frag).
    (!(a:A).
         (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
         ==> (f:A->(B)frag) (a:A) = (frag_0:(B)frag))
    ==> (frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
        (c:(A)frag) =
        (frag_0:(B)frag) [1]
proof
  let f be A->(B)frag;
  let c be (A)frag;
  assume !(a:A).
             (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
             ==> (f:A->(B)frag) (a:A) = (frag_0:(B)frag) [2];
  !(x:A).
      (x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
      ==> (frag_cmul:int->(B)frag->(B)frag)
          ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
          (frag_0:(B)frag) =
          (frag_0:(B)frag) [3]
  proof
    let x be A;
    assume (x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC FRAG_MODULE),2,4;
  !(x:A).
      (x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
      ==> (\(a:A).
               (frag_cmul:int->(B)frag->(B)frag)
               ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
               ((f:A->(B)frag) (a:A)))
          (x:A) =
          (neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
          (frag_add:(B)frag->(B)frag->(B)frag) [5]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [NEUTRAL_FRAG_ADD])),2,3;
  (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag)
  ((frag_support:(A)frag->A->bool) (c:(A)frag))
  (\(a:A).
       (frag_cmul:int->(B)frag->(B)frag)
       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
       ((f:A->(B)frag) (a:A))) =
  (neutral:((B)frag->(B)frag->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD)),2,5;
  (iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
  (frag_add:(B)frag->(B)frag->(B)frag)
  ((frag_support:(A)frag->A->bool) (c:(A)frag))
  (\(a:A).
       (frag_cmul:int->(B)frag->(B)frag)
       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
       ((f:A->(B)frag) (a:A))) =
  (frag_0:(B)frag) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NEUTRAL_FRAG_ADD]),2,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [frag_extend]),2,7;
|miz}));;

let FRAG_SUPPORT_FRAG_EXTEND = Miz3_inline.prove
 (`!f:A->B frag c.
        frag_support(frag_extend f c) SUBSET
        UNIONS {frag_support(f a) | a IN frag_support c}`,
  ("@binding:Library/frag.ml:318:4:FRAG_SUPPORT_FRAG_EXTEND:0", {miz|!(f:A->(B)frag) (c:(A)frag).
    (frag_support:(B)frag->B->bool)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
    (c:(A)frag)) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool)
    {(frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)) | (a:A) IN
                                                              (frag_support:(A)frag->A->bool)
                                                              (c:(A)frag)} [1]
proof
  !(c:(A)frag) (f:A->(B)frag).
      (frag_support:(B)frag->B->bool)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag) (f:A->(B)frag)
      (c:(A)frag)) SUBSET
      (UNIONS:((B->bool)->bool)->B->bool)
      {(frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)) | (a:A) IN
                                                                (frag_support:(A)frag->A->bool)
                                                                (c:(A)frag)} [2]
  proof
    let c be (A)frag;
    let f be A->(B)frag;
    !(x:A).
    (x:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
    ==> (\(i:A).
             (frag_support:(B)frag->B->bool)
             ((frag_cmul:int->(B)frag->(B)frag)
              ((dest_frag:(A)frag->A->int) (c:(A)frag) (i:A))
             ((f:A->(B)frag) (i:A))))
        (x:A) SUBSET
        (\(a:A).
             (frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)))
        (x:A) [3]
      by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [FRAG_SUPPORT_CMUL])));
    (UNIONS:((B->bool)->bool)->B->bool)
    ((IMAGE:(A->B->bool)->(A->bool)->(B->bool)->bool)
     (\(i:A).
          (frag_support:(B)frag->B->bool)
          ((frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (c:(A)frag) (i:A))
          ((f:A->(B)frag) (i:A))))
    ((frag_support:(A)frag->A->bool) (c:(A)frag))) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool)
    ((IMAGE:(A->B->bool)->(A->bool)->(B->bool)->bool)
     (\(a:A). (frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)))
    ((frag_support:(A)frag->A->bool) (c:(A)frag))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC UNIONS_MONO_IMAGE),3;
    (UNIONS:((B->bool)->bool)->B->bool)
    {(frag_support:(B)frag->B->bool)
     ((\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (i:A)) | (i:A) | (i:A) IN
                      (frag_support:(A)frag->A->bool) (c:(A)frag)} SUBSET
    (UNIONS:((B->bool)->bool)->B->bool)
    {(frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)) | (a:A) IN
                                                              (frag_support:(A)frag->A->bool)
                                                              (c:(A)frag)} [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIMPLE_IMAGE])),4;
    (frag_support:(B)frag->B->bool)
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     ((frag_support:(A)frag->A->bool) (c:(A)frag))
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A)))) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool)
    {(frag_support:(B)frag->B->bool)
     ((\(a:A).
           (frag_cmul:int->(B)frag->(B)frag)
           ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
           ((f:A->(B)frag) (a:A)))
     (i:A)) | (i:A) | (i:A) IN
                      (frag_support:(A)frag->A->bool) (c:(A)frag)}
    ==> (frag_support:(B)frag->B->bool)
        ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
         (frag_add:(B)frag->(B)frag->(B)frag)
         ((frag_support:(A)frag->A->bool) (c:(A)frag))
        (\(a:A).
             (frag_cmul:int->(B)frag->(B)frag)
             ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
             ((f:A->(B)frag) (a:A)))) SUBSET
        (UNIONS:((B->bool)->bool)->B->bool)
        {(frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)) | (a:A) IN
                                                                  (frag_support:(A)frag->A->bool)
                                                                  (c:(A)frag)} [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS))),5;
    (frag_support:(B)frag->B->bool)
    ((iterate:((B)frag->(B)frag->(B)frag)->(A->bool)->(A->(B)frag)->(B)frag)
     (frag_add:(B)frag->(B)frag->(B)frag)
     ((frag_support:(A)frag->A->bool) (c:(A)frag))
    (\(a:A).
         (frag_cmul:int->(B)frag->(B)frag)
         ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
         ((f:A->(B)frag) (a:A)))) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool)
    {(frag_support:(B)frag->B->bool) ((f:A->(B)frag) (a:A)) | (a:A) IN
                                                              (frag_support:(A)frag->A->bool)
                                                              (c:(A)frag)} [7]
      by MIZ3_HOL_BRANCHES [] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_SUM)) lhand) snd)),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FRAG_EXPANSION = Miz3_inline.prove
 (`!x:A frag. x = frag_extend frag_of x`,
  ("@binding:Library/frag.ml:328:4:FRAG_EXPANSION:0", {miz|!(x:(A)frag).
    (x:(A)frag) =
    (frag_extend:(A->(A)frag)->(A)frag->(A)frag) (frag_of:A->(A)frag)
    (x:(A)frag) [1]
proof
  let x be (A)frag;
  !(b:A).
      (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A) =
      (dest_frag:(A)frag->A->int)
      ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       ((frag_support:(A)frag->A->bool) (x:(A)frag))
      (\(a:A).
           (frag_cmul:int->(A)frag->(A)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((frag_of:A->(A)frag) (a:A))))
      (b:A) [2]
  proof
    let b be A;
    !(a:A) (k:A->bool).
        (dest_frag:(A)frag->A->int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:A->bool)
        (\(a:A).
             (frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((frag_of:A->(A)frag) (a:A))))
        (b:A) =
        (if (b:A) IN (k:A->bool)
         then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
         else (int_of_num:num->int)0) /\
        ~((a:A) IN (k:A->bool)) /\
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
            (if (b:A) = (a:A)
             then (int_of_num:num->int)1
             else (int_of_num:num->int)0))
            (if (b:A) IN (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) =
            (if (b:A) IN (a:A) INSERT (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) [3]
    proof
      let a be A;
      let k be A->bool;
      (b:A) = (a:A)
      ==> (dest_frag:(A)frag->A->int)
          ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (k:A->bool)
          (\(a:A).
               (frag_cmul:int->(A)frag->(A)frag)
               ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
               ((frag_of:A->(A)frag) (a:A))))
          (b:A) =
          (if (b:A) IN (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) /\
          ~((a:A) IN (k:A->bool)) /\
          (FINITE:(A->bool)->bool) (k:A->bool)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
          (if (b:A) = (a:A)
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0))
          (if (b:A) IN (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) =
          (if (b:A) IN (a:A) INSERT (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) [4]
      proof
        assume (b:A) = (a:A) [5];
        (dest_frag:(A)frag->A->int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:A->bool)
        (\(a:A).
             (frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((frag_of:A->(A)frag) (a:A))))
        (a:A) =
        (if (a:A) IN (k:A->bool)
         then (dest_frag:(A)frag->A->int) (x:(A)frag) (a:A)
         else (int_of_num:num->int)0) /\
        ~((a:A) IN (k:A->bool)) /\
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
            ((int_of_num:num->int)1))
            ((int_of_num:num->int)0) =
            (dest_frag:(A)frag->A->int) (x:(A)frag) (a:A) [6]
          by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),5;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_INSERT]),5,6;
      ~((b:A) = (a:A))
      ==> (dest_frag:(A)frag->A->int)
          ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
           (frag_add:(A)frag->(A)frag->(A)frag)
           (k:A->bool)
          (\(a:A).
               (frag_cmul:int->(A)frag->(A)frag)
               ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
               ((frag_of:A->(A)frag) (a:A))))
          (b:A) =
          (if (b:A) IN (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) /\
          ~((a:A) IN (k:A->bool)) /\
          (FINITE:(A->bool)->bool) (k:A->bool)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
          (if (b:A) = (a:A)
           then (int_of_num:num->int)1
           else (int_of_num:num->int)0))
          (if (b:A) IN (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) =
          (if (b:A) IN (a:A) INSERT (k:A->bool)
           then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
           else (int_of_num:num->int)0) [7]
      proof
        assume ~((b:A) = (a:A)) [8];
        (dest_frag:(A)frag->A->int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:A->bool)
        (\(a:A).
             (frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((frag_of:A->(A)frag) (a:A))))
        (b:A) =
        (if (b:A) IN (k:A->bool)
         then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
         else (int_of_num:num->int)0) /\
        ~((a:A) IN (k:A->bool)) /\
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
            ((int_of_num:num->int)0))
            (if (b:A) IN (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) =
            (if (b:A) IN (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) [9]
          by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_INSERT]),8,9;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b:A = a")),4,7;
    !(x':A) (k:A->bool).
        (dest_frag:(A)frag->A->int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:A->bool)
        (\(a:A).
             (frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((frag_of:A->(A)frag) (a:A))))
        (b:A) =
        (if (b:A) IN (k:A->bool)
         then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
         else (int_of_num:num->int)0) /\
        ~((x':A) IN (k:A->bool)) /\
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
            (if (b:A) = (x':A)
             then (int_of_num:num->int)1
             else (int_of_num:num->int)0))
            (if (b:A) IN (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) =
            (if (b:A) IN (x':A) INSERT (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "k:A->bool"]),3;
    !(x':A) (k:A->bool).
        (dest_frag:(A)frag->A->int)
        ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
         (frag_add:(A)frag->(A)frag->(A)frag)
         (k:A->bool)
        (\(a:A).
             (frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
             ((frag_of:A->(A)frag) (a:A))))
        (b:A) =
        (if (b:A) IN (k:A->bool)
         then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
         else (int_of_num:num->int)0) /\
        ~((x':A) IN (k:A->bool)) /\
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (dest_frag:(A)frag->A->int)
            ((frag_add:(A)frag->(A)frag->(A)frag)
             ((frag_cmul:int->(A)frag->(A)frag)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
             ((frag_of:A->(A)frag) (x':A)))
            ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:A->bool)
            (\(a:A).
                 (frag_cmul:int->(A)frag->(A)frag)
                 ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                 ((frag_of:A->(A)frag) (a:A)))))
            (b:A) =
            (if (b:A) IN (x':A) INSERT (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) [11]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF]),10;
    (dest_frag:(A)frag->A->int)
    ((neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
    (frag_add:(A)frag->(A)frag->(A)frag))
    (b:A) =
    (if (b:A) IN {}
     then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
     else (int_of_num:num->int)0) /\
    (!(x':A) (k:A->bool).
         (dest_frag:(A)frag->A->int)
         ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)
          (k:A->bool)
         (\(a:A).
              (frag_cmul:int->(A)frag->(A)frag)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
              ((frag_of:A->(A)frag) (a:A))))
         (b:A) =
         (if (b:A) IN (k:A->bool)
          then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
          else (int_of_num:num->int)0) /\
         ~((x':A) IN (k:A->bool)) /\
         (FINITE:(A->bool)->bool) (k:A->bool)
         ==> (dest_frag:(A)frag->A->int)
             ((frag_add:(A)frag->(A)frag->(A)frag)
              ((frag_cmul:int->(A)frag->(A)frag)
               ((dest_frag:(A)frag->A->int) (x:(A)frag) (x':A))
              ((frag_of:A->(A)frag) (x':A)))
             ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
              (frag_add:(A)frag->(A)frag->(A)frag)
              (k:A->bool)
             (\(a:A).
                  (frag_cmul:int->(A)frag->(A)frag)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                  ((frag_of:A->(A)frag) (a:A)))))
             (b:A) =
             (if (b:A) IN (x':A) INSERT (k:A->bool)
              then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
              else (int_of_num:num->int)0)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; NEUTRAL_FRAG_ADD; DEST_FRAG_0]),11;
    (dest_frag:(A)frag->A->int)
    ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
     (frag_add:(A)frag->(A)frag->(A)frag)
     {}
    (\(a:A).
         (frag_cmul:int->(A)frag->(A)frag)
         ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
         ((frag_of:A->(A)frag) (a:A))))
    (b:A) =
    (if (b:A) IN {}
     then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
     else (int_of_num:num->int)0) /\
    (!(x':A) (k:A->bool).
         (dest_frag:(A)frag->A->int)
         ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
          (frag_add:(A)frag->(A)frag->(A)frag)
          (k:A->bool)
         (\(a:A).
              (frag_cmul:int->(A)frag->(A)frag)
              ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
              ((frag_of:A->(A)frag) (a:A))))
         (b:A) =
         (if (b:A) IN (k:A->bool)
          then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
          else (int_of_num:num->int)0) /\
         ~((x':A) IN (k:A->bool)) /\
         (FINITE:(A->bool)->bool) (k:A->bool)
         ==> (dest_frag:(A)frag->A->int)
             ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
              (frag_add:(A)frag->(A)frag->(A)frag)
              ((x':A) INSERT (k:A->bool))
             (\(a:A).
                  (frag_cmul:int->(A)frag->(A)frag)
                  ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                  ((frag_of:A->(A)frag) (a:A))))
             (b:A) =
             (if (b:A) IN (x':A) INSERT (k:A->bool)
              then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
              else (int_of_num:num->int)0)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),12;
    !(k:A->bool).
        (FINITE:(A->bool)->bool) (k:A->bool)
        ==> (dest_frag:(A)frag->A->int)
            ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:A->bool)
            (\(a:A).
                 (frag_cmul:int->(A)frag->(A)frag)
                 ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
                 ((frag_of:A->(A)frag) (a:A))))
            (b:A) =
            (if (b:A) IN (k:A->bool)
             then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
             else (int_of_num:num->int)0) [14]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),13;
    (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A) =
    (if ~((dest_frag:(A)frag->A->int) (x:(A)frag) (b:A) =
          (int_of_num:num->int)0)
     then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
     else (int_of_num:num->int)0) [15] from MESON_TAC [];
    (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A) =
    (if (b:A) IN (frag_support:(A)frag->A->bool) (x:(A)frag)
     then (dest_frag:(A)frag->A->int) (x:(A)frag) (b:A)
     else (int_of_num:num->int)0) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_support; IN_ELIM_THM]),15;
  qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!k. FINITE k\n        ==> dest_frag(iterate frag_add k\n                        (\\a:A. frag_cmul (dest_frag x a) (frag_of a))) b =\n            if b IN k then dest_frag x b else &0")
  (fun th -> SIMP_TAC [th; FINITE_FRAG_SUPPORT])),14,16;
  !(x':A).
      (dest_frag:(A)frag->A->int) (x:(A)frag) (x':A) =
      (dest_frag:(A)frag->A->int)
      ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
       (frag_add:(A)frag->(A)frag->(A)frag)
       ((frag_support:(A)frag->A->bool) (x:(A)frag))
      (\(a:A).
           (frag_cmul:int->(A)frag->(A)frag)
           ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
           ((frag_of:A->(A)frag) (a:A))))
      (x':A) [17]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "b:A")),2;
  (dest_frag:(A)frag->A->int) (x:(A)frag) =
  (dest_frag:(A)frag->A->int)
  ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
   (frag_add:(A)frag->(A)frag->(A)frag)
   ((frag_support:(A)frag->A->bool) (x:(A)frag))
  (\(a:A).
       (frag_cmul:int->(A)frag->(A)frag)
       ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
       ((frag_of:A->(A)frag) (a:A)))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [o_THM; FUN_EQ_THM; I_THM]),17;
  (x:(A)frag) =
  (iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
  (frag_add:(A)frag->(A)frag->(A)frag)
  ((frag_support:(A)frag->A->bool) (x:(A)frag))
  (\(a:A).
       (frag_cmul:int->(A)frag->(A)frag)
       ((dest_frag:(A)frag->A->int) (x:(A)frag) (a:A))
       ((frag_of:A->(A)frag) (a:A))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [frag_tybij] (parse_term "dest_frag x = dest_frag y ==> x = y"))),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [frag_extend]),19;
|miz}));;

let FRAG_CLOSURE_SUB_CMUL = Miz3_inline.prove
 (`!P:A frag->bool.
        P frag_0 /\
        (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2))
        ==> !a c. P c ==> P(frag_cmul a c)`,
  ("@binding:Library/frag.ml:348:4:FRAG_CLOSURE_SUB_CMUL:0", {miz|!(P:(A)frag->bool).
    (P:(A)frag->bool) (frag_0:(A)frag) /\
    (!(c1:(A)frag) (c2:(A)frag).
         (P:(A)frag->bool) (c1:(A)frag) /\
         (P:(A)frag->bool) (c2:(A)frag)
         ==> (P:(A)frag->bool)
             ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)))
    ==> (!(a:int) (c:(A)frag).
             (P:(A)frag->bool) (c:(A)frag)
             ==> (P:(A)frag->bool)
                 ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                 (c:(A)frag))) [1]
proof
  let P be (A)frag->bool;
  (!(c1:(A)frag) (c2:(A)frag).
       (P:(A)frag->bool) (c1:(A)frag) /\ (P:(A)frag->bool) (c2:(A)frag)
       ==> (P:(A)frag->bool)
           ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
           (c2:(A)frag)))
  ==> (P:(A)frag->bool) (frag_0:(A)frag)
  ==> (!(a:int) (c:(A)frag).
           (P:(A)frag->bool) (c:(A)frag)
           ==> (P:(A)frag->bool)
               ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag))) [2]
  proof
    assume !(c1:(A)frag) (c2:(A)frag).
               (P:(A)frag->bool) (c1:(A)frag) /\
               (P:(A)frag->bool) (c2:(A)frag)
               ==> (P:(A)frag->bool)
                   ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
                   (c2:(A)frag)) [3];
    assume (P:(A)frag->bool) (frag_0:(A)frag) [4];
    !(c:(A)frag).
        (P:(A)frag->bool) (c:(A)frag)
        ==> (!(a:int).
                 (P:(A)frag->bool)
                 ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                 (c:(A)frag))) [5]
    proof
      let c be (A)frag;
      (P:(A)frag->bool) (c:(A)frag)
      ==> (!(a:int).
               (P:(A)frag->bool)
               ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag))) [6]
      proof
        assume (P:(A)frag->bool) (c:(A)frag) [7];
        (P:(A)frag->bool)
        ((frag_cmul:int->(A)frag->(A)frag) ((int_of_num:num->int)0)
        (c:(A)frag)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [DEST_FRAG_0; FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0")]),4,3,7;
        !(n:num).
            (P:(A)frag->bool)
            ((frag_cmul:int->(A)frag->(A)frag)
             ((int_of_num:num->int)(n:num))
            (c:(A)frag))
            ==> (P:(A)frag->bool)
                ((frag_cmul:int->(A)frag->(A)frag)
                 ((int_of_num:num->int)((SUC:num->num) (n:num)))
                (c:(A)frag)) [9]
        proof
          let n be num;
          assume (P:(A)frag->bool)
                 ((frag_cmul:int->(A)frag->(A)frag)
                  ((int_of_num:num->int)(n:num))
                 (c:(A)frag)) [10];
          (P:(A)frag->bool)
          ((frag_sub:(A)frag->(A)frag->(A)frag)
           ((frag_cmul:int->(A)frag->(A)frag)
            ((int_of_num:num->int)(n:num))
           (c:(A)frag))
          ((frag_sub:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
          (c:(A)frag))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [DEST_FRAG_0; FRAG_MODULE (parse_term "frag_cmul (&0) x = frag_0")]),4,3,7,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM INT_OF_NUM_SUC;
  FRAG_MODULE
    (parse_term
       "frag_cmul (a + &1) x = frag_sub (frag_cmul a x) (frag_sub frag_0 x)")]),4,3,7,10,11;
        !(n:num).
            (P:(A)frag->bool)
            ((frag_cmul:int->(A)frag->(A)frag)
             ((int_of_num:num->int)(n:num))
            (c:(A)frag)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),4,3,7,8,9;
        (!(n:num).
             (P:(A)frag->bool)
             ((frag_cmul:int->(A)frag->(A)frag)
              ((int_of_num:num->int)(n:num))
             (c:(A)frag)))
        ==> (!(a:int).
                 (P:(A)frag->bool)
                 ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                 (c:(A)frag))) [13]
        proof
          assume !(n:num).
                     (P:(A)frag->bool)
                     ((frag_cmul:int->(A)frag->(A)frag)
                      ((int_of_num:num->int)(n:num))
                     (c:(A)frag)) [14];
          !(a:int).
              (P:(A)frag->bool)
              ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag)) [15]
          proof
            let a be int;
            (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
            ==> (P:(A)frag->bool)
                ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag)) [16]
            proof
              assume (int_le:int->int->bool) ((int_of_num:num->int)0)
                     (a:int) [17];
              !(a:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)0)
                  (a:int)
                  ==> (P:(A)frag->bool)
                      ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                      (c:(A)frag)) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [GSYM INT_FORALL_POS]),4,3,7,14;
              (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
              ==> (P:(A)frag->bool)
                  ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                  (c:(A)frag)) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "a:int"), (parse_term "a:int"))),4,3,7,14,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0:int <= a")),4,3,7,14,17,19;
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_neg:int->int) (a:int))
            ==> (P:(A)frag->bool)
                ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag)) [20]
            proof
              assume (int_le:int->int->bool) ((int_of_num:num->int)0)
                     ((int_neg:int->int) (a:int)) [21];
              !(a:int).
                  (int_le:int->int->bool) ((int_of_num:num->int)0)
                  (a:int)
                  ==> (P:(A)frag->bool)
                      ((frag_sub:(A)frag->(A)frag->(A)frag)
                       (frag_0:(A)frag)
                      ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                      (c:(A)frag))) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [GSYM INT_FORALL_POS]),4,3,7,14;
              (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((int_neg:int->int) (a:int))
              ==> (P:(A)frag->bool)
                  ((frag_sub:(A)frag->(A)frag->(A)frag)
                   (frag_0:(A)frag)
                  ((frag_cmul:int->(A)frag->(A)frag)
                   ((int_neg:int->int) (a:int))
                  (c:(A)frag))) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "--a:int"), (parse_term "a:int"))),4,3,7,14,22;
              (P:(A)frag->bool)
              ((frag_sub:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
              ((frag_cmul:int->(A)frag->(A)frag)
               ((int_neg:int->int) (a:int))
              (c:(A)frag))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0:int <= --a")),4,3,7,14,21,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [FRAG_MODULE
     (parse_term "frag_cmul a x = frag_sub frag_0 (frag_cmul (--a) x)")]),4,3,7,14,21,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC (INT_ARITH (parse_term "&0:int <= a \\/ &0 <= --a"))),4,3,7,14,16,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),4,3,7,14,15;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. (P:(A frag)->bool) (frag_cmul (&n) c)")
  ASSUME_TAC),4,3,7,12,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
    !(c:(A)frag) (a:int).
        (P:(A)frag->bool) (c:(A)frag)
        ==> (P:(A)frag->bool)
            ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag)) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let FRAG_INDUCTION = Miz3_inline.prove
 (`!P:A frag->bool s.
        P frag_0 /\
        (!a. a IN s ==> P(frag_of a)) /\
        (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2))
        ==> !c. frag_support c SUBSET s ==> P c`,
  ("@binding:Library/frag.ml:370:4:FRAG_INDUCTION:0", {miz|!(P:(A)frag->bool) (s:A->bool).
    (P:(A)frag->bool) (frag_0:(A)frag) /\
    (!(a:A).
         (a:A) IN (s:A->bool)
         ==> (P:(A)frag->bool) ((frag_of:A->(A)frag) (a:A))) /\
    (!(c1:(A)frag) (c2:(A)frag).
         (P:(A)frag->bool) (c1:(A)frag) /\
         (P:(A)frag->bool) (c2:(A)frag)
         ==> (P:(A)frag->bool)
             ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)))
    ==> (!(c:(A)frag).
             (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
             (s:A->bool)
             ==> (P:(A)frag->bool) (c:(A)frag)) [1]
proof
  !(s:A->bool) (P:(A)frag->bool).
      (P:(A)frag->bool) (frag_0:(A)frag) /\
      (!(a:A).
           (a:A) IN (s:A->bool)
           ==> (P:(A)frag->bool) ((frag_of:A->(A)frag) (a:A))) /\
      (!(c1:(A)frag) (c2:(A)frag).
           (P:(A)frag->bool) (c1:(A)frag) /\
           (P:(A)frag->bool) (c2:(A)frag)
           ==> (P:(A)frag->bool)
               ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
               (c2:(A)frag)))
      ==> (!(c:(A)frag).
               (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
               (s:A->bool)
               ==> (P:(A)frag->bool) (c:(A)frag)) [2]
  proof
    let s be A->bool;
    let P be (A)frag->bool;
    (!(c1:(A)frag) (c2:(A)frag).
         (P:(A)frag->bool) (c1:(A)frag) /\
         (P:(A)frag->bool) (c2:(A)frag)
         ==> (P:(A)frag->bool)
             ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)))
    ==> (!(a:A).
             (a:A) IN (s:A->bool)
             ==> (P:(A)frag->bool) ((frag_of:A->(A)frag) (a:A)))
    ==> (P:(A)frag->bool) (frag_0:(A)frag)
    ==> (!(c:(A)frag).
             (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
             (s:A->bool)
             ==> (P:(A)frag->bool) (c:(A)frag)) [3]
    proof
      assume !(c1:(A)frag) (c2:(A)frag).
                 (P:(A)frag->bool) (c1:(A)frag) /\
                 (P:(A)frag->bool) (c2:(A)frag)
                 ==> (P:(A)frag->bool)
                     ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
                     (c2:(A)frag)) [4];
      assume !(a:A).
                 (a:A) IN (s:A->bool)
                 ==> (P:(A)frag->bool) ((frag_of:A->(A)frag) (a:A)) [5];
      assume (P:(A)frag->bool) (frag_0:(A)frag) [6];
      (!(a:int) (c:(A)frag).
           (P:(A)frag->bool) (c:(A)frag)
           ==> (P:(A)frag->bool)
               ((frag_cmul:int->(A)frag->(A)frag) (a:int) (c:(A)frag)))
      ==> (!(c:(A)frag).
               (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
               (s:A->bool)
               ==> (P:(A)frag->bool) (c:(A)frag)) [7]
      proof
        assume !(a:int) (c:(A)frag).
                   (P:(A)frag->bool) (c:(A)frag)
                   ==> (P:(A)frag->bool)
                       ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                       (c:(A)frag)) [8];
        !(c:(A)frag).
            (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
            (s:A->bool)
            ==> (P:(A)frag->bool)
                ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                 (frag_add:(A)frag->(A)frag->(A)frag)
                 ((frag_support:(A)frag->A->bool) (c:(A)frag))
                (\(a:A).
                     (frag_cmul:int->(A)frag->(A)frag)
                     ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                     ((frag_of:A->(A)frag) (a:A)))) [9]
        proof
          let c be (A)frag;
          !(x:A) (k:A->bool).
              (k:A->bool) SUBSET (s:A->bool)
              ==> (x:A) IN (s:A->bool)
              ==> (FINITE:(A->bool)->bool) (k:A->bool)
              ==> ~((x:A) IN (k:A->bool))
              ==> ((k:A->bool) SUBSET (s:A->bool)
                   ==> (P:(A)frag->bool)
                       ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                        (frag_add:(A)frag->(A)frag->(A)frag)
                        (k:A->bool)
                       (\(a:A).
                            (frag_cmul:int->(A)frag->(A)frag)
                            ((dest_frag:(A)frag->A->int) (c:(A)frag)
                            (a:A))
                            ((frag_of:A->(A)frag) (a:A)))))
              ==> (P:(A)frag->bool)
                  ((frag_add:(A)frag->(A)frag->(A)frag)
                   ((frag_cmul:int->(A)frag->(A)frag)
                    ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
                   ((frag_of:A->(A)frag) (x:A)))
                  ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                   (frag_add:(A)frag->(A)frag->(A)frag)
                   (k:A->bool)
                  (\(a:A).
                       (frag_cmul:int->(A)frag->(A)frag)
                       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                       ((frag_of:A->(A)frag) (a:A))))) [10]
          proof
            let x be A;
            let k be A->bool;
            assume (k:A->bool) SUBSET (s:A->bool) [11];
            assume (x:A) IN (s:A->bool) [12];
            assume (FINITE:(A->bool)->bool) (k:A->bool) [13];
            assume ~((x:A) IN (k:A->bool)) [14];
            assume (k:A->bool) SUBSET (s:A->bool)
                   ==> (P:(A)frag->bool)
                       ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                        (frag_add:(A)frag->(A)frag->(A)frag)
                        (k:A->bool)
                       (\(a:A).
                            (frag_cmul:int->(A)frag->(A)frag)
                            ((dest_frag:(A)frag->A->int) (c:(A)frag)
                            (a:A))
                            ((frag_of:A->(A)frag) (a:A)))) [15];
            (P:(A)frag->bool) ((frag_of:A->(A)frag) (x:A)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,15,14,13,12,11;
            (P:(A)frag->bool)
            ((frag_cmul:int->(A)frag->(A)frag)
             ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
            ((frag_of:A->(A)frag) (x:A))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,8,15,14,13,12,11,16;
            (P:(A)frag->bool)
            ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:A->bool)
            (\(a:A).
                 (frag_cmul:int->(A)frag->(A)frag)
                 ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                 ((frag_of:A->(A)frag) (a:A)))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,8,15,14,13,12,11,11;
            (P:(A)frag->bool)
            ((frag_sub:(A)frag->(A)frag->(A)frag)
             ((frag_cmul:int->(A)frag->(A)frag)
              ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
             ((frag_of:A->(A)frag) (x:A)))
            ((frag_sub:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
            ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
             (frag_add:(A)frag->(A)frag->(A)frag)
             (k:A->bool)
            (\(a:A).
                 (frag_cmul:int->(A)frag->(A)frag)
                 ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                 ((frag_of:A->(A)frag) (a:A)))))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ (FIRST_ASSUM MATCH_MP_TAC) CONJ_TAC)),6,5,4,8,15,14,13,12,11,17,6,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [FRAG_MODULE (parse_term "frag_add x y = frag_sub x (frag_sub frag_0 y)")]),6,5,4,8,15,14,13,12,11,19;
          !(x:A) (k:A->bool).
              ((k:A->bool) SUBSET (s:A->bool)
               ==> (P:(A)frag->bool)
                   ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                    (frag_add:(A)frag->(A)frag->(A)frag)
                    (k:A->bool)
                   (\(a:A).
                        (frag_cmul:int->(A)frag->(A)frag)
                        ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                        ((frag_of:A->(A)frag) (a:A))))) /\
              ~((x:A) IN (k:A->bool)) /\
              (FINITE:(A->bool)->bool) (k:A->bool)
              ==> (x:A) IN (s:A->bool) /\
                  (k:A->bool) SUBSET (s:A->bool)
              ==> (P:(A)frag->bool)
                  ((frag_add:(A)frag->(A)frag->(A)frag)
                   ((frag_cmul:int->(A)frag->(A)frag)
                    ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
                   ((frag_of:A->(A)frag) (x:A)))
                  ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                   (frag_add:(A)frag->(A)frag->(A)frag)
                   (k:A->bool)
                  (\(a:A).
                       (frag_cmul:int->(A)frag->(A)frag)
                       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                       ((frag_of:A->(A)frag) (a:A))))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,8,10;
          ({} SUBSET (s:A->bool)
           ==> (P:(A)frag->bool)
               ((neutral:((A)frag->(A)frag->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag))) /\
          (!(x:A) (k:A->bool).
               ((k:A->bool) SUBSET (s:A->bool)
                ==> (P:(A)frag->bool)
                    ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                     (frag_add:(A)frag->(A)frag->(A)frag)
                     (k:A->bool)
                    (\(a:A).
                         (frag_cmul:int->(A)frag->(A)frag)
                         ((dest_frag:(A)frag->A->int) (c:(A)frag)
                         (a:A))
                         ((frag_of:A->(A)frag) (a:A))))) /\
               ~((x:A) IN (k:A->bool)) /\
               (FINITE:(A->bool)->bool) (k:A->bool)
               ==> (x:A) INSERT (k:A->bool) SUBSET (s:A->bool)
               ==> (P:(A)frag->bool)
                   ((frag_add:(A)frag->(A)frag->(A)frag)
                    ((frag_cmul:int->(A)frag->(A)frag)
                     ((dest_frag:(A)frag->A->int) (c:(A)frag) (x:A))
                    ((frag_of:A->(A)frag) (x:A)))
                   ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                    (frag_add:(A)frag->(A)frag->(A)frag)
                    (k:A->bool)
                   (\(a:A).
                        (frag_cmul:int->(A)frag->(A)frag)
                        ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                        ((frag_of:A->(A)frag) (a:A)))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NEUTRAL_FRAG_ADD; INSERT_SUBSET]),6,5,4,8,20;
          ({} SUBSET (s:A->bool)
           ==> (P:(A)frag->bool)
               ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                (frag_add:(A)frag->(A)frag->(A)frag)
                {}
               (\(a:A).
                    (frag_cmul:int->(A)frag->(A)frag)
                    ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                    ((frag_of:A->(A)frag) (a:A))))) /\
          (!(x:A) (k:A->bool).
               ((k:A->bool) SUBSET (s:A->bool)
                ==> (P:(A)frag->bool)
                    ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                     (frag_add:(A)frag->(A)frag->(A)frag)
                     (k:A->bool)
                    (\(a:A).
                         (frag_cmul:int->(A)frag->(A)frag)
                         ((dest_frag:(A)frag->A->int) (c:(A)frag)
                         (a:A))
                         ((frag_of:A->(A)frag) (a:A))))) /\
               ~((x:A) IN (k:A->bool)) /\
               (FINITE:(A->bool)->bool) (k:A->bool)
               ==> (x:A) INSERT (k:A->bool) SUBSET (s:A->bool)
               ==> (P:(A)frag->bool)
                   ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                    (frag_add:(A)frag->(A)frag->(A)frag)
                    ((x:A) INSERT (k:A->bool))
                   (\(a:A).
                        (frag_cmul:int->(A)frag->(A)frag)
                        ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                        ((frag_of:A->(A)frag) (a:A))))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]),6,5,4,8,21;
          !(k:A->bool).
              (FINITE:(A->bool)->bool) (k:A->bool)
              ==> (k:A->bool) SUBSET (s:A->bool)
              ==> (P:(A)frag->bool)
                  ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
                   (frag_add:(A)frag->(A)frag->(A)frag)
                   (k:A->bool)
                  (\(a:A).
                       (frag_cmul:int->(A)frag->(A)frag)
                       ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                       ((frag_of:A->(A)frag) (a:A)))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,5,4,8,22;
          (FINITE:(A->bool)->bool)
          ((frag_support:(A)frag->A->bool) (c:(A)frag))
          ==> (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
              (s:A->bool)
          ==> (P:(A)frag->bool)
              ((iterate:((A)frag->(A)frag->(A)frag)->(A->bool)->(A->(A)frag)->(A)frag)
               (frag_add:(A)frag->(A)frag->(A)frag)
               ((frag_support:(A)frag->A->bool) (c:(A)frag))
              (\(a:A).
                   (frag_cmul:int->(A)frag->(A)frag)
                   ((dest_frag:(A)frag->A->int) (c:(A)frag) (a:A))
                   ((frag_of:A->(A)frag) (a:A)))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "frag_support(c:A frag)"), (parse_term "k:A->bool"))),6,5,4,8,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "c:A frag") FINITE_FRAG_SUPPORT)),6,5,4,8,24;
        !(c:(A)frag).
            (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
            (s:A->bool)
            ==> (P:(A)frag->bool)
                ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
                 (frag_of:A->(A)frag)
                (c:(A)frag)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [frag_extend; o_THM]),6,5,4,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) BINDER_CONV RAND_CONV) RAND_CONV) [FRAG_EXPANSION]),6,5,4,8,25;
      ((P:(A)frag->bool) (frag_0:(A)frag) /\
       (!(c1:(A)frag) (c2:(A)frag).
            (P:(A)frag->bool) (c1:(A)frag) /\
            (P:(A)frag->bool) (c2:(A)frag)
            ==> (P:(A)frag->bool)
                ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
                (c2:(A)frag)))
       ==> (!(a:int) (c:(A)frag).
                (P:(A)frag->bool) (c:(A)frag)
                ==> (P:(A)frag->bool)
                    ((frag_cmul:int->(A)frag->(A)frag) (a:int)
                    (c:(A)frag))))
      ==> (!(c:(A)frag).
               (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
               (s:A->bool)
               ==> (P:(A)frag->bool) (c:(A)frag)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "P:A frag->bool") FRAG_CLOSURE_SUB_CMUL)),6,5,4,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FRAG_EXTEND_COMPOSE = Miz3_inline.prove
 (`!(f:B->C frag) (g:A->B) c.
        frag_extend f (frag_extend (frag_of o g) c) = frag_extend (f o g) c`,
  ("@binding:Library/frag.ml:392:4:FRAG_EXTEND_COMPOSE:0", {miz|!(f:B->(C)frag) (g:A->B) (c:(A)frag).
    (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
     ((frag_of:B->(B)frag) o (g:A->B))
    (c:(A)frag)) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag)
    ((f:B->(C)frag) o (g:A->B))
    (c:(A)frag) [1]
proof
  let f be B->(C)frag;
  !(g:A->B) (c:(A)frag).
      (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
      ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
       ((frag_of:B->(B)frag) o (g:A->B))
      (c:(A)frag)) =
      (frag_extend:(A->(C)frag)->(A)frag->(C)frag)
      ((f:B->(C)frag) o (g:A->B))
      (c:(A)frag) [2]
  proof
    let g be A->B;
    (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
    ((frag_of:B->(B)frag) o (g:A->B))
    (frag_0:(A)frag)) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag) ((f:B->(C)frag) o (g:A->B))
    (frag_0:(A)frag) /\
    (!(a:A).
    (a:A) IN (:A)
    ==> (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
    ((frag_of:B->(B)frag) o (g:A->B))
    ((frag_of:A->(A)frag) (a:A))) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag)
    ((f:B->(C)frag) o (g:A->B))
    ((frag_of:A->(A)frag) (a:A))) /\
    (!(c1:(A)frag) (c2:(A)frag).
    (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
    ((frag_of:B->(B)frag) o (g:A->B))
    (c1:(A)frag)) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag) ((f:B->(C)frag) o (g:A->B))
    (c1:(A)frag) /\
    (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
    ((frag_of:B->(B)frag) o (g:A->B))
    (c2:(A)frag)) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag) ((f:B->(C)frag) o (g:A->B))
    (c2:(A)frag)
    ==> (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
    ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
    ((frag_of:B->(B)frag) o (g:A->B))
    ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag) (c2:(A)frag))) =
    (frag_extend:(A->(C)frag)->(A)frag->(C)frag)
    ((f:B->(C)frag) o (g:A->B))
    ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag) (c2:(A)frag))) [3]
      by SIMP_TAC [FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM];
    !(c:(A)frag).
        (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET (:A)
        ==> (frag_extend:(B->(C)frag)->(B)frag->(C)frag) (f:B->(C)frag)
            ((frag_extend:(A->(B)frag)->(A)frag->(B)frag)
             ((frag_of:B->(B)frag) o (g:A->B))
            (c:(A)frag)) =
            (frag_extend:(A->(C)frag)->(A)frag->(C)frag)
            ((f:B->(C)frag) o (g:A->B))
            (c:(A)frag) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FRAG_INDUCTION),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [SUBSET_UNIV]
     (parse_term "(!c. frag_support c SUBSET UNIV ==> P c) ==> (!c. P c)"))),4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let FRAG_SPLIT = Miz3_inline.prove
 (`!c s t:A->bool.
        frag_support c SUBSET s UNION t
        ==> ?d e. frag_support d SUBSET s /\ frag_support e SUBSET t /\
                  frag_add d e = c`,
  ("@binding:Library/frag.ml:400:4:FRAG_SPLIT:0", {miz|!(c:(A)frag) (s:A->bool) (t:A->bool).
    (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
    (s:A->bool) UNION (t:A->bool)
    ==> (?(d:(A)frag) (e:(A)frag).
             (frag_support:(A)frag->A->bool) (d:(A)frag) SUBSET
             (s:A->bool) /\
             (frag_support:(A)frag->A->bool) (e:(A)frag) SUBSET
             (t:A->bool) /\
             (frag_add:(A)frag->(A)frag->(A)frag) (d:(A)frag)
             (e:(A)frag) =
             (c:(A)frag)) [1]
proof
  !(s:A->bool) (t:A->bool) (c:(A)frag).
      (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
      (s:A->bool) UNION (t:A->bool)
      ==> (?(d:(A)frag) (e:(A)frag).
               (frag_support:(A)frag->A->bool) (d:(A)frag) SUBSET
               (s:A->bool) /\
               (frag_support:(A)frag->A->bool) (e:(A)frag) SUBSET
               (t:A->bool) /\
               (frag_add:(A)frag->(A)frag->(A)frag) (d:(A)frag)
               (e:(A)frag) =
               (c:(A)frag)) [2]
  proof
    let s t be A->bool;
    let c be (A)frag;
    assume (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
           (s:A->bool) UNION (t:A->bool) [3];
    !(a:A).
        (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
        ==> (frag_support:(A)frag->A->bool)
            (if (a:A) IN (s:A->bool)
             then (frag_of:A->(A)frag) (a:A)
             else (frag_0:(A)frag)) SUBSET
            (s:A->bool) [4]
    proof
      let a be A;
      assume (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag) [5];
      (a:A) IN (s:A->bool)
      ==> (frag_support:(A)frag->A->bool) ((frag_of:A->(A)frag) (a:A)) SUBSET
          (s:A->bool) [6]
      proof
        assume (a:A) IN (s:A->bool) [7];
        {(a:A)} SUBSET (s:A->bool) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),3,5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,5,7,8;
      ~((a:A) IN (s:A->bool))
      ==> (frag_support:(A)frag->A->bool) (frag_0:(A)frag) SUBSET
          (s:A->bool) [9]
      proof
        assume ~((a:A) IN (s:A->bool)) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,5,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,5,6,9;
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool)
     ((\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_of:A->(A)frag) (f:A)
           else (frag_0:(A)frag))
     (a:A)) | (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)} SUBSET
    (s:A->bool) [11]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])),3,4;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool)
     ((\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_of:A->(A)frag) (f:A)
           else (frag_0:(A)frag))
     (a:A)) | (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)}
    ==> (frag_support:(A)frag->A->bool)
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (f:A)
              else (frag_0:(A)frag))
        (c:(A)frag)) SUBSET
        (s:A->bool) [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS))),3,11;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag)) SUBSET
    (s:A->bool) [13] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND)) lhand)
     snd)),3,12;
    !(a:A).
        (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)
        ==> (frag_support:(A)frag->A->bool)
            (if (a:A) IN (s:A->bool)
             then (frag_0:(A)frag)
             else (frag_of:A->(A)frag) (a:A)) SUBSET
            (t:A->bool) [14]
    proof
      let a be A;
      assume (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag) [15];
      (a:A) IN (s:A->bool)
      ==> (frag_support:(A)frag->A->bool) (frag_0:(A)frag) SUBSET
          (t:A->bool) [16]
      proof
        assume (a:A) IN (s:A->bool) [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,15,17;
      ~((a:A) IN (s:A->bool))
      ==> (frag_support:(A)frag->A->bool) ((frag_of:A->(A)frag) (a:A)) SUBSET
          (t:A->bool) [18]
      proof
        assume ~((a:A) IN (s:A->bool)) [19];
        {(a:A)} SUBSET (t:A->bool) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),3,15,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF]),3,15,19,20;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,15,16,18;
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool)
     ((\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_0:(A)frag)
           else (frag_of:A->(A)frag) (f:A))
     (a:A)) | (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)} SUBSET
    (t:A->bool) [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])),3,14;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(frag_support:(A)frag->A->bool)
     ((\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_0:(A)frag)
           else (frag_of:A->(A)frag) (f:A))
     (a:A)) | (a:A) IN (frag_support:(A)frag->A->bool) (c:(A)frag)}
    ==> (frag_support:(A)frag->A->bool)
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (f:A))
        (c:(A)frag)) SUBSET
        (t:A->bool) [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS))),3,21;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) SUBSET
    (t:A->bool) [23] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND)) lhand)
     snd)),3,22;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag)) SUBSET
    (s:A->bool) /\
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) SUBSET
    (t:A->bool) [24] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,13,23;
    (frag_add:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
    (frag_0:(A)frag) =
    (frag_0:(A)frag) [25] from CONV_TAC FRAG_MODULE;
    !(a:A).
        (a:A) IN (s:A->bool) UNION (t:A->bool)
        ==> (frag_add:(A)frag->(A)frag->(A)frag)
            (if (a:A) IN (s:A->bool)
             then (frag_of:A->(A)frag) (a:A)
             else (frag_0:(A)frag))
            (if (a:A) IN (s:A->bool)
             then (frag_0:(A)frag)
             else (frag_of:A->(A)frag) (a:A)) =
            (frag_of:A->(A)frag) (a:A) [26]
    proof
      let a be A;
      assume (a:A) IN (s:A->bool) UNION (t:A->bool) [27];
      (a:A) IN (s:A->bool)
      ==> (frag_add:(A)frag->(A)frag->(A)frag)
          ((frag_of:A->(A)frag) (a:A))
          (if (T:bool)
           then (frag_0:(A)frag)
           else (frag_of:A->(A)frag) (a:A)) =
          (frag_of:A->(A)frag) (a:A) [28]
      proof
        assume (a:A) IN (s:A->bool) [29];
        (frag_add:(A)frag->(A)frag->(A)frag)
        ((frag_of:A->(A)frag) (a:A))
        (frag_0:(A)frag) =
        (frag_of:A->(A)frag) (a:A) [30]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC FRAG_MODULE),27,29;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),27,29,30;
      ~((a:A) IN (s:A->bool))
      ==> (frag_add:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
          (if (F:bool)
           then (frag_0:(A)frag)
           else (frag_of:A->(A)frag) (a:A)) =
          (frag_of:A->(A)frag) (a:A) [31]
      proof
        assume ~((a:A) IN (s:A->bool)) [32];
        (frag_add:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
        ((frag_of:A->(A)frag) (a:A)) =
        (frag_of:A->(A)frag) (a:A) [33]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC FRAG_MODULE),27,32;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),27,32,33;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),27,28,31;
    !(c1:(A)frag) (c2:(A)frag).
        (frag_add:(A)frag->(A)frag->(A)frag)
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (f:A)
              else (frag_0:(A)frag))
        (c1:(A)frag))
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (f:A))
        (c1:(A)frag)) =
        (c1:(A)frag) /\
        (frag_add:(A)frag->(A)frag->(A)frag)
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (f:A)
              else (frag_0:(A)frag))
        (c2:(A)frag))
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (f:A))
        (c2:(A)frag)) =
        (c2:(A)frag)
        ==> (frag_add:(A)frag->(A)frag->(A)frag)
            ((frag_sub:(A)frag->(A)frag->(A)frag)
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_of:A->(A)frag) (f:A)
                   else (frag_0:(A)frag))
             (c1:(A)frag))
            ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
             (\(f:A).
                  if (f:A) IN (s:A->bool)
                  then (frag_of:A->(A)frag) (f:A)
                  else (frag_0:(A)frag))
            (c2:(A)frag)))
            ((frag_sub:(A)frag->(A)frag->(A)frag)
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_0:(A)frag)
                   else (frag_of:A->(A)frag) (f:A))
             (c1:(A)frag))
            ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
             (\(f:A).
                  if (f:A) IN (s:A->bool)
                  then (frag_0:(A)frag)
                  else (frag_of:A->(A)frag) (f:A))
            (c2:(A)frag))) =
            (frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
            (c2:(A)frag) [34] from CONV_TAC FRAG_MODULE;
    (!(a:A).
         (a:A) IN (s:A->bool) UNION (t:A->bool)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             (if (a:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (a:A)
              else (frag_0:(A)frag))
             (if (a:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (a:A)) =
             (frag_of:A->(A)frag) (a:A)) /\
    (!(c1:(A)frag) (c2:(A)frag).
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c1:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c1:(A)frag)) =
         (c1:(A)frag) /\
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c2:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c2:(A)frag)) =
         (c2:(A)frag)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             ((frag_sub:(A)frag->(A)frag->(A)frag)
              ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
               (\(f:A).
                    if (f:A) IN (s:A->bool)
                    then (frag_of:A->(A)frag) (f:A)
                    else (frag_0:(A)frag))
              (c1:(A)frag))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_of:A->(A)frag) (f:A)
                   else (frag_0:(A)frag))
             (c2:(A)frag)))
             ((frag_sub:(A)frag->(A)frag->(A)frag)
              ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
               (\(f:A).
                    if (f:A) IN (s:A->bool)
                    then (frag_0:(A)frag)
                    else (frag_of:A->(A)frag) (f:A))
              (c1:(A)frag))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_0:(A)frag)
                   else (frag_of:A->(A)frag) (f:A))
             (c2:(A)frag))) =
             (frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)) [35]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),26,34;
    (frag_add:(A)frag->(A)frag->(A)frag) (frag_0:(A)frag)
    (frag_0:(A)frag) =
    (frag_0:(A)frag) /\
    (!(a:A).
         (a:A) IN (s:A->bool) UNION (t:A->bool)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             (if (a:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (a:A)
              else (frag_0:(A)frag))
             (if (a:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (a:A)) =
             (frag_of:A->(A)frag) (a:A)) /\
    (!(c1:(A)frag) (c2:(A)frag).
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c1:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c1:(A)frag)) =
         (c1:(A)frag) /\
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c2:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c2:(A)frag)) =
         (c2:(A)frag)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             ((frag_sub:(A)frag->(A)frag->(A)frag)
              ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
               (\(f:A).
                    if (f:A) IN (s:A->bool)
                    then (frag_of:A->(A)frag) (f:A)
                    else (frag_0:(A)frag))
              (c1:(A)frag))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_of:A->(A)frag) (f:A)
                   else (frag_0:(A)frag))
             (c2:(A)frag)))
             ((frag_sub:(A)frag->(A)frag->(A)frag)
              ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
               (\(f:A).
                    if (f:A) IN (s:A->bool)
                    then (frag_0:(A)frag)
                    else (frag_of:A->(A)frag) (f:A))
              (c1:(A)frag))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_0:(A)frag)
                   else (frag_of:A->(A)frag) (f:A))
             (c2:(A)frag))) =
             (frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)) [36]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),25,35;
    (frag_add:(A)frag->(A)frag->(A)frag)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (frag_0:(A)frag))
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (frag_0:(A)frag)) =
    (frag_0:(A)frag) /\
    (!(a:A).
         (a:A) IN (s:A->bool) UNION (t:A->bool)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_of:A->(A)frag) (f:A)
                   else (frag_0:(A)frag))
             ((frag_of:A->(A)frag) (a:A)))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_0:(A)frag)
                   else (frag_of:A->(A)frag) (f:A))
             ((frag_of:A->(A)frag) (a:A))) =
             (frag_of:A->(A)frag) (a:A)) /\
    (!(c1:(A)frag) (c2:(A)frag).
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c1:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c1:(A)frag)) =
         (c1:(A)frag) /\
         (frag_add:(A)frag->(A)frag->(A)frag)
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_of:A->(A)frag) (f:A)
               else (frag_0:(A)frag))
         (c2:(A)frag))
         ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
          (\(f:A).
               if (f:A) IN (s:A->bool)
               then (frag_0:(A)frag)
               else (frag_of:A->(A)frag) (f:A))
         (c2:(A)frag)) =
         (c2:(A)frag)
         ==> (frag_add:(A)frag->(A)frag->(A)frag)
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_of:A->(A)frag) (f:A)
                   else (frag_0:(A)frag))
             ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)))
             ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
              (\(f:A).
                   if (f:A) IN (s:A->bool)
                   then (frag_0:(A)frag)
                   else (frag_of:A->(A)frag) (f:A))
             ((frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag))) =
             (frag_sub:(A)frag->(A)frag->(A)frag) (c1:(A)frag)
             (c2:(A)frag)) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF]),36;
    !(c:(A)frag).
        (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
        (s:A->bool) UNION (t:A->bool)
        ==> (frag_add:(A)frag->(A)frag->(A)frag)
            ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
             (\(f:A).
                  if (f:A) IN (s:A->bool)
                  then (frag_of:A->(A)frag) (f:A)
                  else (frag_0:(A)frag))
            (c:(A)frag))
            ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
             (\(f:A).
                  if (f:A) IN (s:A->bool)
                  then (frag_0:(A)frag)
                  else (frag_of:A->(A)frag) (f:A))
            (c:(A)frag)) =
            (c:(A)frag) [38]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FRAG_INDUCTION),37;
    (frag_support:(A)frag->A->bool) (c:(A)frag) SUBSET
    (s:A->bool) UNION (t:A->bool)
    ==> (frag_add:(A)frag->(A)frag->(A)frag)
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_of:A->(A)frag) (f:A)
              else (frag_0:(A)frag))
        (c:(A)frag))
        ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
         (\(f:A).
              if (f:A) IN (s:A->bool)
              then (frag_0:(A)frag)
              else (frag_of:A->(A)frag) (f:A))
        (c:(A)frag)) =
        (c:(A)frag) [39]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "c:A frag"), (parse_term "c:A frag"))),38;
    (frag_add:(A)frag->(A)frag->(A)frag)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag))
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) =
    (c:(A)frag) [40] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,39;
    ((frag_support:(A)frag->A->bool)
     ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
      (\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_of:A->(A)frag) (f:A)
           else (frag_0:(A)frag))
     (c:(A)frag)) SUBSET
     (s:A->bool) /\
     (frag_support:(A)frag->A->bool)
     ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
      (\(f:A).
           if (f:A) IN (s:A->bool)
           then (frag_0:(A)frag)
           else (frag_of:A->(A)frag) (f:A))
     (c:(A)frag)) SUBSET
     (t:A->bool)) /\
    (frag_add:(A)frag->(A)frag->(A)frag)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag))
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) =
    (c:(A)frag) [41] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,24,40;
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag)) SUBSET
    (s:A->bool) /\
    (frag_support:(A)frag->A->bool)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) SUBSET
    (t:A->bool) /\
    (frag_add:(A)frag->(A)frag->(A)frag)
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_of:A->(A)frag) (f:A)
          else (frag_0:(A)frag))
    (c:(A)frag))
    ((frag_extend:(A->(A)frag)->(A)frag->(A)frag)
     (\(f:A).
          if (f:A) IN (s:A->bool)
          then (frag_0:(A)frag)
          else (frag_of:A->(A)frag) (f:A))
    (c:(A)frag)) =
    (c:(A)frag) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC]),3,41;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "frag_extend (\\f. if f IN s then frag_of f else frag_0) c:A frag";
  parse_term
    "frag_extend (\\f. if f IN s then frag_0 else frag_of f) c:A frag"]),3,42;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

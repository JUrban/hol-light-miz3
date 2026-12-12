(* ========================================================================= *)
(* Sigma_1 completeness of Robinson's axioms Q.                              *)
(* ========================================================================= *)

let robinson = new_definition
 `robinson =
        (!!0 (!!1 (Suc(V 0) === Suc(V 1) --> V 0 === V 1))) &&
        (!!1 (Not(V 1 === Z) <-> ??0 (V 1 === Suc(V 0)))) &&
        (!!1 (Z ++ V 1 === V 1)) &&
        (!!0 (!!1 (Suc(V 0) ++ V 1 === Suc(V 0 ++ V 1)))) &&
        (!!1 (Z ** V 1 === Z)) &&
        (!!0 (!!1 (Suc(V 0) ** V 1 === V 1 ++ V 0 ** V 1))) &&
        (!!0 (!!1 (V 0 <<= V 1 <-> ??2 (V 0 ++ V 2 === V 1)))) &&
        (!!0 (!!1 (V 0 << V 1 <-> Suc(V 0) <<= V 1)))`;;

(* ------------------------------------------------------------------------- *)
(* Individual "axioms" and their instances.                                  *)
(* ------------------------------------------------------------------------- *)

let [suc_inj; num_cases; add_0; add_suc; mul_0; mul_suc; le_def; lt_def] =
  [(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:5:suc_inj:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
  (((!! :num->form->form)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
   ((((-->) :form->form->form)
     ((((===) :term->term->form)
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((===) :term->term->form)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  0)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:14:num_cases:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
  ((((<->) :form->form->form)
    ((Not :form->form)
     ((((===) :term->term->form)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (Z :term))))
   (((?? :num->form->form) ((NUMERAL :num->num) (_0 :num)))
    ((((===) :term->term->form)
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((Suc :term->term)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  1)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:25:add_0:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
  ((((===) :term->term->form)
    ((((++) :term->term->term) (Z :term))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((V :num->term) ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  2)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:32:add_suc:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
  (((!! :num->form->form)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
   ((((===) :term->term->form)
     ((((++) :term->term->term)
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((Suc :term->term)
     ((((++) :term->term->term)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  3)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:41:mul_0:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
  ((((===) :term->term->form)
    ((((**) :term->term->term) (Z :term))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) (Z :term)))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  4)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:48:mul_suc:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
  (((!! :num->form->form)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
   ((((===) :term->term->form)
     ((((**) :term->term->term)
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((++) :term->term->term)
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((**) :term->term->term)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  5)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:57:le_def:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
  (((!! :num->form->form)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
   ((((<->) :form->form->form)
     ((((<<=) :term->term->form)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  6)";
|miz});(Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:20:65:lt_def:0" {miz|((((|--) :(form->bool)->form->bool)
  ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
   (EMPTY :form->bool)))
 (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
  (((!! :num->form->form)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
   ((((<->) :form->form->form)
     ((((<<) :term->term->form)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((<<=) :term->term->form)
      ((Suc :term->term)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE [META_AND]\n        (GEN_REWRITE_RULE RAND_CONV [robinson]\n           (MATCH_MP assume (SET_RULE (parse_term \"robinson IN {robinson}\"))))))\n  7)";
|miz})];;

let suc_inj' = Miz3_inline.prove
 (`!s t. {robinson} |-- Suc(s) === Suc(t) --> s === t`,
  ("@binding:Arithmetic/sigmacomplete.ml:24:4:suc_inj':0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((===) :term->term->form) ((Suc :term->term) (s :term)))
        ((Suc :term->term) (t :term))))
      ((((===) :term->term->form) (s :term)) (t :term)))))))) [1] by REWRITE_TAC [specl_rule [parse_term "s:term"; parse_term "t:term"] suc_inj];
|miz}));;

let num_cases' = Miz3_inline.prove
 (`!t z. ~(z IN FVT t)
           ==> {robinson} |--  (Not(t === Z) <-> ??z (t === Suc(V z)))`,
  ("@binding:Arithmetic/sigmacomplete.ml:28:4:num_cases':0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  (((!) :(num->bool)->bool)
   (\(z :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (z :num))
        ((FVT :term->num->bool) (t :term)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((<->) :form->form->form)
        ((Not :form->form)
         ((((===) :term->term->form) (t :term)) (Z :term))))
       (((?? :num->form->form) (z :num))
        ((((===) :term->term->form) (t :term))
         ((Suc :term->term) ((V :num->term) (z :num)))))))))))) [1]
proof
  let t be term;
  let z be num;
  assume ~((z:num) IN (FVT:term->num->bool) (t:term)) [2];
  (((!) :(num->bool)->bool)
   (\(z' :num).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((COND :bool->num->num->num)
           ((((IN) :num->(num->bool)->bool)
             ((NUMERAL :num->num) (_0 :num)))
            ((FVT :term->num->bool) (t :term))))
          ((VARIANT :(num->bool)->num)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             ((FVT :term->num->bool) (t :term)))
            ((((INSERT) :num->(num->bool)->num->bool)
              ((NUMERAL :num->num) (_0 :num))) (EMPTY :num->bool)))))
         ((NUMERAL :num->num) (_0 :num)))) (z' :num)))
     ((((==>) :bool->bool->bool)
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((<->) :form->form->form)
          ((Not :form->form)
           ((((===) :term->term->form) (t :term)) (Z :term))))
         (((?? :num->form->form) (z' :num))
          ((((===) :term->term->form) (t :term))
           ((Suc :term->term) ((V :num->term) (z' :num))))))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((<->) :form->form->form)
         ((Not :form->form)
          ((((===) :term->term->form) (t :term)) (Z :term))))
        (((?? :num->form->form) (z :num))
         ((((===) :term->term->form) (t :term))
          ((Suc :term->term) ((V :num->term) (z :num))))))))))) [3]
  proof
    let z' be num;
    assume (if 0 IN (FVT:term->num->bool) (t:term)
            then (VARIANT:(num->bool)->num)
                 ((FVT:term->num->bool) (t:term) UNION {0})
            else 0) =
           (z':num) [4];
    0 IN (FVT:term->num->bool) (t:term)
    ==> ~((VARIANT:(num->bool)->num)
          ((FVT:term->num->bool) (t:term) UNION {0}) IN
          (FVT:term->num->bool) (t:term)) [5]
    proof
      assume 0 IN (FVT:term->num->bool) (t:term) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [SET_RULE (parse_term "a IN s ==> s UNION {a} = s");
  VARIANT_FINITE;
  FVT_FINITE]),2,4,6;
    ~(0 IN (FVT:term->num->bool) (t:term)) ==> ~(F:bool) [7]
    proof
      assume ~(0 IN (FVT:term->num->bool) (t:term)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [SET_RULE (parse_term "a IN s ==> s UNION {a} = s");
  VARIANT_FINITE;
  FVT_FINITE]),2,4,8;
    ~((if 0 IN (FVT:term->num->bool) (t:term)
       then (VARIANT:(num->bool)->num)
            ((FVT:term->num->bool) (t:term) UNION {0})
       else 0) IN
      (FVT:term->num->bool) (t:term)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),2,4,5,7;
    ~((z':num) IN (FVT:term->num->bool) (t:term)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "z'"),2,4,9;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (z' :num))
        ((FVT :term->num->bool) (t :term)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((<->) :form->form->form)
        (((?? :num->form->form) (z' :num))
         ((((===) :term->term->form) (t :term))
          ((Suc :term->term) ((V :num->term) (z' :num))))))
       (((?? :num->form->form) (z :num))
        ((((===) :term->term->form) (t :term))
         ((Suc :term->term) ((V :num->term) (z :num)))))))) [11]
    proof
      assume ~((z':num) IN (FVT:term->num->bool) (t:term)) [12];
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (z' :num)) (z :num)))
       ((((/\) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            (((?? :num->form->form) (z' :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num))))))
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num))))))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num))))))
          (((?? :num->form->form) (z' :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num))))))))) [13]
      proof
        assume (z':num) = (z:num) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [imp_refl]),2,4,12,14;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :num->num->bool) (z' :num)) (z :num))))
       ((((/\) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            (((?? :num->form->form) (z' :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num))))))
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num))))))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num))))))
          (((?? :num->form->form) (z' :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num))))))))) [15]
      proof
        assume ~((z':num) = (z:num)) [16];
        !(x:num).
            (x:num) IN (FVT:term->num->bool) (t:term)
            ==> (if (x:num) = (z:num)
                 then (V:num->term) (z':num)
                 else (V:num->term) (x:num)) =
                (V:num->term) (x:num) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),2,4,12,16;
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FVT :term->num->bool) (t :term))))
           ((((=) :term->term->bool)
             (((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (z' :num))) (x :num)))
            ((V :num->term) (x :num)))))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ASSIGN]),2,4,12,16,17;
        ((((=) :term->term->bool)
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z :num))
             ((V :num->term) (z' :num)))) (t :term))) (t :term)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TRIVIAL),2,4,12,16,18;
        ((((=) :term->term->bool) (t :term))
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (z :num))
            ((V :num->term) (z' :num)))) (t :term))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),2,4,12,16,19;
        ((((=) :(term->form)->(term->form)->bool)
          (((===) :term->term->form) (t :term)))
         (((===) :term->term->form)
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z :num))
             ((V :num->term) (z' :num)))) (t :term)))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,12,16,20;
        ((((=) :form->form->bool)
          ((((===) :term->term->form) (t :term))
           ((Suc :term->term) ((V :num->term) (z' :num)))))
         ((((===) :term->term->form)
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z :num))
              ((V :num->term) (z' :num)))) (t :term)))
          ((Suc :term->term) ((V :num->term) (z' :num))))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),2,4,12,16,21;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num)))))
          ((((===) :term->term->form)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (z' :num)))) (t :term)))
           ((Suc :term->term) ((V :num->term) (z' :num)))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (MESON [imp_refl] (parse_term "p = q ==> A |-- p --> q"))),2,4,12,16,22;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num)))))
          ((((===) :term->term->form)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (z' :num)))) (t :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z :num))
              ((V :num->term) (z' :num))))
            ((Suc :term->term) ((V :num->term) (z :num))))))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; ASSIGN]),2,4,12,16,23;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num)))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (z :num))
             ((V :num->term) (z' :num))))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [formsubst]),2,4,12,16,24;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num)))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (z' :num))))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (z' :num))))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num))))))
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num)))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [iexists]),2,4,12,16,25;
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (t :term))
                ((Suc :term->term) ((V :num->term) (z' :num)))))
              (q :form))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form) (q :form))
             (((?? :num->form->form) (z :num))
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z :num)))))))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "formsubst (z |=> V z') (t === Suc(V z))")),2,4,12,16,26;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num)))))
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC imp_trans),2,4,12,16,27;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((!! :num->form->form) (z' :num))
          ((((-->) :form->form->form)
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num)))))
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num)))))))) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC gen),2,4,12,16,28;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((!! :num->form->form) (z' :num))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z' :num)))))
             (((?? :num->form->form) (z :num))
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z :num)))))))))
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (z' :num))
           ((FV :form->num->bool)
            (((?? :num->form->form) (z :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num))))))))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE; IN_UNION; IN_SING; FVT]),2,4,12,16,29;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (z' :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num))))))
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ichoose),2,4,12,16,30;
        !(x:num).
            (x:num) IN (FVT:term->num->bool) (t:term)
            ==> (if (x:num) = (z':num)
                 then (V:num->term) (z:num)
                 else (V:num->term) (x:num)) =
                (V:num->term) (x:num) [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),2,4,12,16;
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FVT :term->num->bool) (t :term))))
           ((((=) :term->term->bool)
             (((((|=>) :num->term->num->term) (z' :num))
               ((V :num->term) (z :num))) (x :num)))
            ((V :num->term) (x :num)))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ASSIGN]),2,4,12,16,32;
        ((((=) :term->term->bool)
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z' :num))
             ((V :num->term) (z :num)))) (t :term))) (t :term)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TRIVIAL),2,4,12,16,33;
        ((((=) :term->term->bool) (t :term))
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (z' :num))
            ((V :num->term) (z :num)))) (t :term))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),2,4,12,16,34;
        ((((=) :(term->form)->(term->form)->bool)
          (((===) :term->term->form) (t :term)))
         (((===) :term->term->form)
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z' :num))
             ((V :num->term) (z :num)))) (t :term)))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,12,16,35;
        ((((=) :form->form->bool)
          ((((===) :term->term->form) (t :term))
           ((Suc :term->term) ((V :num->term) (z :num)))))
         ((((===) :term->term->form)
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z' :num))
              ((V :num->term) (z :num)))) (t :term)))
          ((Suc :term->term) ((V :num->term) (z :num))))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),2,4,12,16,36;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num)))))
          ((((===) :term->term->form)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (z' :num))
               ((V :num->term) (z :num)))) (t :term)))
           ((Suc :term->term) ((V :num->term) (z :num)))))) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (MESON [imp_refl] (parse_term "p = q ==> A |-- p --> q"))),2,4,12,16,37;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num)))))
          ((((===) :term->term->form)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (z' :num))
               ((V :num->term) (z :num)))) (t :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z' :num))
              ((V :num->term) (z :num))))
            ((Suc :term->term) ((V :num->term) (z' :num))))))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; ASSIGN]),2,4,12,16,38;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num)))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (z' :num))
             ((V :num->term) (z :num))))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num))))))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [formsubst]),2,4,12,16,39;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num)))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z' :num))
               ((V :num->term) (z :num))))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z' :num))
               ((V :num->term) (z :num))))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num))))))
           (((?? :num->form->form) (z' :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num)))))))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [iexists]),2,4,12,16,40;
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (t :term))
                ((Suc :term->term) ((V :num->term) (z :num)))))
              (q :form))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form) (q :form))
             (((?? :num->form->form) (z' :num))
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z' :num)))))))))) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "formsubst (z' |=> V z) (t === Suc(V z'))")),2,4,12,16,41;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num)))))
          (((?? :num->form->form) (z' :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num))))))) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC imp_trans),2,4,12,16,42;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((!! :num->form->form) (z :num))
          ((((-->) :form->form->form)
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num)))))
           (((?? :num->form->form) (z' :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num)))))))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC gen),2,4,12,16,43;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((!! :num->form->form) (z :num))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z :num)))))
             (((?? :num->form->form) (z' :num))
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z' :num)))))))))
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (z :num))
           ((FV :form->num->bool)
            (((?? :num->form->form) (z' :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z' :num))))))))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE; IN_UNION; IN_SING; FVT]),2,4,12,16,44;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (z :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z :num))))))
          (((?? :num->form->form) (z' :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z' :num))))))) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ichoose),2,4,12,16,45;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             (((?? :num->form->form) (z' :num))
              ((((===) :term->term->form) (t :term))
               ((Suc :term->term) ((V :num->term) (z' :num))))))
            (((?? :num->form->form) (z :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            (((?? :num->form->form) (z :num))
             ((((===) :term->term->form) (t :term))
              ((Suc :term->term) ((V :num->term) (z :num))))))
           (((?? :num->form->form) (z' :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num)))))))) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,12,16,31,46;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [imp_refl]),2,4,12,16,47;
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (z' :num))
            ((((===) :term->term->form) (t :term))
             ((Suc :term->term) ((V :num->term) (z' :num))))))
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((-->) :form->form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))
         (((?? :num->form->form) (z' :num))
          ((((===) :term->term->form) (t :term))
           ((Suc :term->term) ((V :num->term) (z' :num)))))))) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z':num = z")),2,4,12,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC imp_antisym),2,4,12,48;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       (((?? :num->form->form) (z' :num))
        ((((===) :term->term->form) (t :term))
         ((Suc :term->term) ((V :num->term) (z' :num))))))
      (((?? :num->form->form) (z :num))
       ((((===) :term->term->form) (t :term))
        ((Suc :term->term) ((V :num->term) (z :num))))))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(z' IN FVT t)") ASSUME_TAC),2,4,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] iff_trans)),2,4,49;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((Not :form->form)
        ((((===) :term->term->form) (t :term)) (Z :term))))
      (((LET :(num->form)->num->form)
        (\(z :num).
         ((LET_END :form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))))
       ((((COND :bool->num->num->num)
          ((((IN) :num->(num->bool)->bool)
            ((NUMERAL :num->num) (_0 :num)))
           ((FVT :term->num->bool) (t :term))))
         ((VARIANT :(num->bool)->num)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((FVT :term->num->bool) (t :term)))
           ((((INSERT) :num->(num->bool)->num->bool)
             ((NUMERAL :num->num) (_0 :num))) (EMPTY :num->bool)))))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [50]
    by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),2,3;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((Not :form->form)
        ((((===) :term->term->form) (t :term)) (Z :term))))
      (((LET :(num->form)->num->form)
        (\(z :num).
         ((LET_END :form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))))
       ((((COND :bool->num->num->num)
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((IN) :num->(num->bool)->bool)
             ((NUMERAL :num->num) (_0 :num)))
            ((FVT :term->num->bool) (t :term)))))
         ((VARIANT :(num->bool)->num)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((FVT :term->num->bool) (t :term)))
           ((((INSERT) :num->(num->bool)->num->bool)
             ((NUMERAL :num->num) (_0 :num))) (EMPTY :num->bool)))))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [51]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_EQ]),2,50;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((Not :form->form)
        ((((===) :term->term->form) (t :term)) (Z :term))))
      (((LET :(num->form)->num->form)
        (\(z :num).
         ((LET_END :form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))))
       ((((COND :bool->num->num->num)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                 ((((INSERT) :num->(num->bool)->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (EMPTY :num->bool)))
                ((((INSERT) :num->(num->bool)->num->bool)
                  ((NUMERAL :num->num) (_0 :num))) (EMPTY :num->bool)))))
             ((((IN) :num->(num->bool)->bool)
               ((NUMERAL :num->num) (_0 :num)))
              ((FVT :term->num->bool)
               (((((|=>) :num->term->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (t :term)) (y :num))))))))
         ((VARIANT :(num->bool)->num)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((FVT :term->num->bool) (t :term)))
           ((((INSERT) :num->(num->bool)->num->bool)
             ((NUMERAL :num->num) (_0 :num))) (EMPTY :num->bool)))))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [52]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_DIFF; IN_SING; UNWIND_THM2; GSYM CONJ_ASSOC; ASSIGN]),2,51;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((Not :form->form)
        ((((===) :term->term->form) (t :term)) (Z :term))))
      (((LET :(num->form)->num->form)
        (\(z :num).
         ((LET_END :form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term) ((V :num->term) (z :num))))))))
       ((((COND :bool->num->num->num)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((FV :form->num->bool)
                (((?? :num->form->form)
                  ((NUMERAL :num->num) (_0 :num)))
                 ((((===) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((Suc :term->term)
                   ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))
             ((((IN) :num->(num->bool)->bool)
               ((NUMERAL :num->num) (_0 :num)))
              ((FVT :term->num->bool)
               (((((|=>) :num->term->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (t :term)) (y :num))))))))
         ((VARIANT :(num->bool)->num)
          ((FV :form->num->bool)
           ((((===) :term->term->form) (t :term))
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [53]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [FV; FVT; SET_RULE (parse_term "({1} UNION {0}) DELETE 0 = {1} DIFF {0}")]),2,52;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((Not :form->form)
        ((((===) :term->term->form)
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (t :term)))
           ((V :num->term)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (t :term))) (Z :term)))))
      (((LET :(num->form)->num->form)
        (\(z :num).
         ((LET_END :form->form)
          (((?? :num->form->form) (z :num))
           ((((===) :term->term->form)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) (_0 :num)))
                 ((V :num->term) (z :num)))
                ((((|=>) :num->term->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (t :term))))
              ((V :num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term)
                 ((NUMERAL :num->num) (_0 :num)))
                ((V :num->term) (z :num)))
               ((((|=>) :num->term->num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (t :term))))
             ((Suc :term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
       ((((COND :bool->num->num->num)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((FV :form->num->bool)
                (((?? :num->form->form)
                  ((NUMERAL :num->num) (_0 :num)))
                 ((((===) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((Suc :term->term)
                   ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))
             ((((IN) :num->(num->bool)->bool)
               ((NUMERAL :num->num) (_0 :num)))
              ((FVT :term->num->bool)
               (((((|=>) :num->term->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (t :term)) (y :num))))))))
         ((VARIANT :(num->bool)->num)
          ((FV :form->num->bool)
           ((((===) :term->term->form)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) (_0 :num)))
                 ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
                ((((|=>) :num->term->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (t :term))))
              ((V :num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term)
                 ((NUMERAL :num->num) (_0 :num)))
                ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
               ((((|=>) :num->term->num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (t :term))))
             ((Suc :term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [54]
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV TERMSUBST_CONV)),2,53;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((formsubst :(num->term)->form->form)
       ((((|=>) :num->term->num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (t :term)))
      ((((<->) :form->form->form)
        ((Not :form->form)
         ((((===) :term->term->form)
           ((V :num->term)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (Z :term))))
       (((?? :num->form->form) ((NUMERAL :num->num) (_0 :num)))
        ((((===) :term->term->form)
          ((V :num->term)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((Not :form->form)
       ((((===) :term->term->form) (t :term)) (Z :term))))
     (((?? :num->form->form) (z :num))
      ((((===) :term->term->form) (t :term))
       ((Suc :term->term) ((V :num->term) (z :num)))))))) [55]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [formsubst]),2,54;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "t:term") (MATCH_MP spec num_cases))),2,55;
|miz}));;

let add_0' = Miz3_inline.prove
 (`!t. {robinson} |--  Z ++ t === t`,
  ("@binding:Arithmetic/sigmacomplete.ml:57:4:add_0':0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((===) :term->term->form)
     ((((++) :term->term->term) (Z :term)) (t :term))) (t :term))))) [1] by REWRITE_TAC [spec_rule (parse_term "t:term") add_0];
|miz}));;

let add_suc' = Miz3_inline.prove
 (`!s t. {robinson} |--  Suc(s) ++ t === Suc(s ++ t)`,
  ("@binding:Arithmetic/sigmacomplete.ml:61:4:add_suc':0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((Suc :term->term) (s :term)))
        (t :term)))
      ((Suc :term->term)
       ((((++) :term->term->term) (s :term)) (t :term))))))))) [1] by REWRITE_TAC [specl_rule [parse_term "s:term"; parse_term "t:term"] add_suc];
|miz}));;

let mul_0' = Miz3_inline.prove
 (`!t. {robinson} |--  Z ** t === Z`,
  ("@binding:Arithmetic/sigmacomplete.ml:65:4:mul_0':0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((===) :term->term->form)
     ((((**) :term->term->term) (Z :term)) (t :term))) (Z :term))))) [1] by REWRITE_TAC [spec_rule (parse_term "t:term") mul_0];
|miz}));;

let mul_suc' = Miz3_inline.prove
 (`!s t. {robinson} |--  Suc(s) ** t === t ++ s ** t`,
  ("@binding:Arithmetic/sigmacomplete.ml:69:4:mul_suc':0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((**) :term->term->term) ((Suc :term->term) (s :term)))
        (t :term)))
      ((((++) :term->term->term) (t :term))
       ((((**) :term->term->term) (s :term)) (t :term))))))))) [1] by REWRITE_TAC [specl_rule [parse_term "s:term"; parse_term "t:term"] mul_suc];
|miz}));;

let lt_def' = Miz3_inline.prove
 (`!s t. {robinson} |--  (s << t <-> Suc(s) <<= t)`,
  ("@binding:Arithmetic/sigmacomplete.ml:73:4:lt_def':0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<) :term->term->form) (s :term)) (t :term)))
      ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
       (t :term)))))))) [1] by REWRITE_TAC [specl_rule [parse_term "s:term"; parse_term "t:term"] lt_def];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* All ground terms can be evaluated by proof.                               *)
(* ------------------------------------------------------------------------- *)

let SIGMA1_COMPLETE_ADD = Miz3_inline.prove
 (`!m n. {robinson} |-- numeral m ++ numeral n === numeral(m + n)`,
  ("@binding:Arithmetic/sigmacomplete.ml:81:4:SIGMA1_COMPLETE_ADD:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((numeral :num->term) (m :num)))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term) (Z :term))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term) (n :num)))))) [2]
    by ASM_MESON_TAC [add_0'; add_suc'; axiom_funcong; eq_trans; modusponens];
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term)
       ((((+) :num->num->num) ((NUMERAL :num->num) (_0 :num)))
        (n :num))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; numeral]),2;
  (((!) :(num->bool)->bool)
   (\(m :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((++) :term->term->term) ((numeral :num->term) (m :num)))
            ((numeral :num->term) (n :num))))
          ((numeral :num->term)
           ((((+) :num->num->num) (m :num)) (n :num))))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form)
          ((((++) :term->term->term)
            ((numeral :num->term) ((SUC :num->num) (m :num))))
           ((numeral :num->term) (n :num))))
         ((numeral :num->term)
          ((((+) :num->num->num) ((SUC :num->num) (m :num))) (n :num)))))))))) [4]
  proof
    let m be num;
    assume (((!) :(num->bool)->bool)
            (\(n :num).
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form)
                ((((++) :term->term->term)
                  ((numeral :num->term) (m :num)))
                 ((numeral :num->term) (n :num))))
               ((numeral :num->term)
                ((((+) :num->num->num) (m :num)) (n :num))))))) [5];
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term) ((numeral :num->term) (m :num))))
          ((numeral :num->term) (n :num))))
        ((Suc :term->term)
         ((numeral :num->term)
          ((((+) :num->num->num) (m :num)) (n :num)))))))) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [add_0'; add_suc'; axiom_funcong; eq_trans; modusponens]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; numeral]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let SIGMA1_COMPLETE_MUL = Miz3_inline.prove
 (`!m n. {robinson} |-- (numeral m ** numeral n === numeral(m * n))`,
  ("@binding:Arithmetic/sigmacomplete.ml:86:4:SIGMA1_COMPLETE_MUL:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((**) :term->term->term) ((numeral :num->term) (m :num)))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term) ((((*) :num->num->num) (m :num)) (n :num))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((**) :term->term->term) (Z :term))
        ((numeral :num->term) (n :num)))) (Z :term))))) [2]
    by ASM_MESON_TAC [mul_0'];
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((**) :term->term->term)
         ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term)
       ((((*) :num->num->num) ((NUMERAL :num->num) (_0 :num)))
        (n :num))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; numeral]),2;
  (((!) :(num->bool)->bool)
   (\(m :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((**) :term->term->term) ((numeral :num->term) (m :num)))
            ((numeral :num->term) (n :num))))
          ((numeral :num->term)
           ((((*) :num->num->num) (m :num)) (n :num))))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form)
          ((((**) :term->term->term)
            ((numeral :num->term) ((SUC :num->num) (m :num))))
           ((numeral :num->term) (n :num))))
         ((numeral :num->term)
          ((((*) :num->num->num) ((SUC :num->num) (m :num))) (n :num)))))))))) [4]
  proof
    let m be num;
    assume (((!) :(num->bool)->bool)
            (\(n :num).
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form)
                ((((**) :term->term->term)
                  ((numeral :num->term) (m :num)))
                 ((numeral :num->term) (n :num))))
               ((numeral :num->term)
                ((((*) :num->num->num) (m :num)) (n :num))))))) [5];
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((**) :term->term->term)
           ((Suc :term->term) ((numeral :num->term) (m :num))))
          ((numeral :num->term) (n :num))))
        ((numeral :num->term)
         ((((+) :num->num->num)
           ((((*) :num->num->num) (m :num)) (n :num))) (n :num))))))) [6]
    proof
      let n be num;
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((**) :term->term->term)
           ((Suc :term->term) ((numeral :num->term) (m :num))))
          ((numeral :num->term) (n :num))))
        ((((++) :term->term->term) ((numeral :num->term) (n :num)))
         ((numeral :num->term)
          ((((*) :num->num->num) (m :num)) (n :num)))))) [7] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [mul_suc';
  eq_trans_rule;
  axiom_funcong;
  imp_trans;
  modusponens;
  imp_swap;
  add_assum;
  axiom_eqrefl]),5;
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((++) :term->term->term) ((numeral :num->term) (n :num)))
          ((numeral :num->term)
           ((((*) :num->num->num) (m :num)) (n :num)))))
        ((numeral :num->term)
         ((((+) :num->num->num)
           ((((*) :num->num->num) (m :num)) (n :num))) (n :num))))) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SIGMA1_COMPLETE_ADD; ADD_SYM; eq_trans_rule]),5;
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((**) :term->term->term)
             ((Suc :term->term) ((numeral :num->term) (m :num))))
            ((numeral :num->term) (n :num))))
          ((((++) :term->term->term) ((numeral :num->term) (n :num)))
           ((numeral :num->term)
            ((((*) :num->num->num) (m :num)) (n :num)))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form)
          ((((++) :term->term->term) ((numeral :num->term) (n :num)))
           ((numeral :num->term)
            ((((*) :num->num->num) (m :num)) (n :num)))))
         ((numeral :num->term)
          ((((+) :num->num->num)
            ((((*) :num->num->num) (m :num)) (n :num))) (n :num)))))) [9]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,7,8;
      (((?) :(term->bool)->bool)
       (\(t :term).
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form)
             ((((**) :term->term->term)
               ((Suc :term->term) ((numeral :num->term) (m :num))))
              ((numeral :num->term) (n :num)))) (t :term))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((===) :term->term->form) (t :term))
           ((numeral :num->term)
            ((((+) :num->num->num)
              ((((*) :num->num->num) (m :num)) (n :num))) (n :num)))))))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "numeral(n) ++ numeral(m * n)")),5,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC eq_trans_rule),5,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; numeral]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let SIGMA1_COMPLETE_TERM = Miz3_inline.prove
 (`!v t n. FVT t = {} /\ termval v t = n
           ==> {robinson} |-- (t === numeral n)`,
  ("@binding:Arithmetic/sigmacomplete.ml:96:4:SIGMA1_COMPLETE_TERM:0", {miz|forall v t n.
    FVT t = {} /\ termval v t = n ==> {robinson} |-- t === numeral n
proof
  let v be num->num;
  (forall n. 0 = n ==> {robinson} |-- Z === numeral n) /\
  (forall a.
       (forall n.
            FVT a = {} /\ termval v a = n
            ==> {robinson} |-- a === numeral n)
       ==> (forall n.
                FVT a = {} /\ SUC (termval v a) = n
                ==> {robinson} |-- Suc a === numeral n)) /\
  (forall a0 a1.
       (forall n.
            FVT a0 = {} /\ termval v a0 = n
            ==> {robinson} |-- a0 === numeral n) /\
       (forall n.
            FVT a1 = {} /\ termval v a1 = n
            ==> {robinson} |-- a1 === numeral n)
       ==> (forall n.
                FVT a0 UNION FVT a1 = {} /\
                termval v a0 + termval v a1 = n
                ==> {robinson} |-- a0 ++ a1 === numeral n)) /\
  (forall a0 a1.
       (forall n.
            FVT a0 = {} /\ termval v a0 = n
            ==> {robinson} |-- a0 === numeral n) /\
       (forall n.
            FVT a1 = {} /\ termval v a1 = n
            ==> {robinson} |-- a1 === numeral n)
       ==> (forall n.
                FVT a0 UNION FVT a1 = {} /\
                termval v a0 * termval v a1 = n
                ==> {robinson} |-- a0 ** a1 === numeral n)) [sufficient2]
  proof
    thus forall n. 0 = n ==> {robinson} |-- Z === numeral n
    proof
      let n be num;
      {robinson} |-- Z === numeral 0 [sufficient12] by (REWRITE_TAC [numeral] THEN MESON_TAC [axiom_eqrefl; add_assum]);
    qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient12;
    thus (forall a.
         (forall n.
              FVT a = {} /\ termval v a = n
              ==> {robinson} |-- a === numeral n)
         ==> (forall n.
                  FVT a = {} /\ SUC (termval v a) = n
                  ==> {robinson} |-- Suc a === numeral n)) /\
    (forall a0 a1.
         (forall n.
              FVT a0 = {} /\ termval v a0 = n
              ==> {robinson} |-- a0 === numeral n) /\
         (forall n.
              FVT a1 = {} /\ termval v a1 = n
              ==> {robinson} |-- a1 === numeral n)
         ==> (forall n.
                  FVT a0 UNION FVT a1 = {} /\
                  termval v a0 + termval v a1 = n
                  ==> {robinson} |-- a0 ++ a1 === numeral n)) /\
    (forall a0 a1.
         (forall n.
              FVT a0 = {} /\ termval v a0 = n
              ==> {robinson} |-- a0 === numeral n) /\
         (forall n.
              FVT a1 = {} /\ termval v a1 = n
              ==> {robinson} |-- a1 === numeral n)
         ==> (forall n.
                  FVT a0 UNION FVT a1 = {} /\
                  termval v a0 * termval v a1 = n
                  ==> {robinson} |-- a0 ** a1 === numeral n))
    proof
      forall a.
          (FVT a = {} ==> {robinson} |-- a === numeral (termval v a))
          ==> FVT a = {}
          ==> {robinson} |-- Suc a === numeral (SUC (termval v a)) [branch]
      proof
        let a be term;
        now [sufficient4]
          assume FVT a = {} [hyp];
          thus (FVT a = {} ==> {robinson} |-- a === numeral (termval v a))
          ==> {robinson} |-- Suc a === numeral (SUC (termval v a))
          proof
            {robinson} |-- a === numeral (termval v a)
            ==> {robinson} |-- Suc a === Suc (numeral (termval v a)) [sufficient5] by MESON_TAC
              [SIGMA1_COMPLETE_ADD;
              SIGMA1_COMPLETE_MUL;
              cong_suc;
              cong_add;
              cong_mul;
              eq_trans_rule], hyp;
          qed by ASM_REWRITE_TAC [numeral], hyp, sufficient5;
        end;
      qed by DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th)), sufficient4;
      forall a0 a1.
          (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
          (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
          ==> FVT a0 UNION FVT a1 = {}
          ==> {robinson} |--
              a0 ++ a1 === numeral (termval v a0 + termval v a1) [branch2]
      proof
        let a0 a1 be term;
        now [sufficient6]
          assume FVT a0 UNION FVT a1 = {} [hyp2];
          thus (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
          (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
          ==> {robinson} |-- a0 ++ a1 === numeral (termval v a0 + termval v a1)
          proof
            now [sufficient7]
              assume FVT a0 = {} /\ FVT a1 = {} [hyp3];
              thus (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
              (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
              ==> {robinson} |-- a0 ++ a1 === numeral (termval v a0 + termval v a1)
              proof
                {robinson} |-- a0 === numeral (termval v a0) /\
                {robinson} |-- a1 === numeral (termval v a1)
                ==> {robinson} |-- a0 ++ a1 === numeral (termval v a0 + termval v a1) [sufficient8] by MESON_TAC
                  [SIGMA1_COMPLETE_ADD;
                  SIGMA1_COMPLETE_MUL;
                  cong_suc;
                  cong_add;
                  cong_mul;
                  eq_trans_rule], hyp3;
              qed by ASM_REWRITE_TAC [numeral], hyp3, sufficient8;
            end;
          qed by RULE_ASSUM_TAC (REWRITE_RULE [EMPTY_UNION]), hyp2, sufficient7;
        end;
      qed by DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th)), sufficient6;
      forall a0 a1.
          (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
          (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
          ==> FVT a0 UNION FVT a1 = {}
          ==> {robinson} |--
              a0 ** a1 === numeral (termval v a0 * termval v a1) [branch3]
      proof
        let a0 a1 be term;
        now [sufficient9]
          assume FVT a0 UNION FVT a1 = {} [hyp4];
          thus (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
          (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
          ==> {robinson} |-- a0 ** a1 === numeral (termval v a0 * termval v a1)
          proof
            now [sufficient10]
              assume FVT a0 = {} /\ FVT a1 = {} [hyp5];
              thus (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
              (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
              ==> {robinson} |-- a0 ** a1 === numeral (termval v a0 * termval v a1)
              proof
                {robinson} |-- a0 === numeral (termval v a0) /\
                {robinson} |-- a1 === numeral (termval v a1)
                ==> {robinson} |-- a0 ** a1 === numeral (termval v a0 * termval v a1) [sufficient11] by MESON_TAC
                  [SIGMA1_COMPLETE_ADD;
                  SIGMA1_COMPLETE_MUL;
                  cong_suc;
                  cong_add;
                  cong_mul;
                  eq_trans_rule], hyp5;
              qed by ASM_REWRITE_TAC [numeral], hyp5, sufficient11;
            end;
          qed by RULE_ASSUM_TAC (REWRITE_RULE [EMPTY_UNION]), hyp4, sufficient10;
        end;
      qed by DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th)), sufficient9;
      (forall a.
           (FVT a = {} ==> {robinson} |-- a === numeral (termval v a))
           ==> FVT a = {}
           ==> {robinson} |-- Suc a === numeral (SUC (termval v a))) /\
      (forall a0 a1.
           (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
           (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
           ==> FVT a0 UNION FVT a1 = {}
           ==> {robinson} |--
               a0 ++ a1 === numeral (termval v a0 + termval v a1)) /\
      (forall a0 a1.
           (FVT a0 = {} ==> {robinson} |-- a0 === numeral (termval v a0)) /\
           (FVT a1 = {} ==> {robinson} |-- a1 === numeral (termval v a1))
           ==> FVT a0 UNION FVT a1 = {}
           ==> {robinson} |--
               a0 ** a1 === numeral (termval v a0 * termval v a1)) [sufficient3] by REPEAT CONJ_TAC, branch, branch2, branch3;
    qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(!n. p /\\\\ (x = n) ==> P n) <=> p ==> P x\"),\n      (MESON_TAC [])) in\nREWRITE_TAC [lemma]", sufficient3;
  end;
  (forall n.
       FVT Z = {} /\ termval v Z = n ==> {robinson} |-- Z === numeral n) /\
  (forall a n.
       FVT (V a) = {} /\ termval v (V a) = n
       ==> {robinson} |-- V a === numeral n) /\
  (forall a.
       (forall n.
            FVT a = {} /\ termval v a = n
            ==> {robinson} |-- a === numeral n)
       ==> (forall n.
                FVT (Suc a) = {} /\ termval v (Suc a) = n
                ==> {robinson} |-- Suc a === numeral n)) /\
  (forall a0 a1.
       (forall n.
            FVT a0 = {} /\ termval v a0 = n
            ==> {robinson} |-- a0 === numeral n) /\
       (forall n.
            FVT a1 = {} /\ termval v a1 = n
            ==> {robinson} |-- a1 === numeral n)
       ==> (forall n.
                FVT (a0 ++ a1) = {} /\ termval v (a0 ++ a1) = n
                ==> {robinson} |-- a0 ++ a1 === numeral n)) /\
  (forall a0 a1.
       (forall n.
            FVT a0 = {} /\ termval v a0 = n
            ==> {robinson} |-- a0 === numeral n) /\
       (forall n.
            FVT a1 = {} /\ termval v a1 = n
            ==> {robinson} |-- a1 === numeral n)
       ==> (forall n.
                FVT (a0 ** a1) = {} /\ termval v (a0 ** a1) = n
                ==> {robinson} |-- a0 ** a1 === numeral n)) [sufficient] by REWRITE_TAC [termval; FVT; NOT_INSERT_EMPTY], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Convenient stepping theorems for atoms and other useful lemmas.           *)
(* ------------------------------------------------------------------------- *)

let canonize_clauses =
  (Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:115:4:canonize_clauses:0" {miz|parameter q p be form;
parameter A be form->bool;
parameter x be num;
(((A:form->bool) |-- (True:form)) =
 ((A:form->bool) |-- (False:form) --> (False:form)) /\
 ((A:form->bool) |-- (True:form) --> (False:form)) =
 ((A:form->bool) |-- ((False:form) --> (False:form)) --> (False:form))) /\
(((A:form->bool) |-- (Not:form->form) (p:form)) =
 ((A:form->bool) |-- (p:form) --> (False:form)) /\
 ((A:form->bool) |-- (Not:form->form) (p:form) --> (False:form)) =
 ((A:form->bool) |-- ((p:form) --> (False:form)) --> (False:form))) /\
(((A:form->bool) |-- (p:form) && (q:form)) =
 ((A:form->bool) |--
  ((p:form) --> (q:form) --> (False:form)) --> (False:form)) /\
 ((A:form->bool) |-- (p:form) && (q:form) --> (False:form)) =
 ((A:form->bool) |--
  (((p:form) --> (q:form) --> (False:form)) --> (False:form)) -->
  (False:form))) /\
(((A:form->bool) |-- (p:form) || (q:form)) =
 ((A:form->bool) |--
  (Not:form->form)
  ((Not:form->form) (p:form) && (Not:form->form) (q:form))) /\
 ((A:form->bool) |-- (p:form) || (q:form) --> (False:form)) =
 ((A:form->bool) |--
  (Not:form->form)
  ((Not:form->form) (p:form) && (Not:form->form) (q:form)) -->
  (False:form))) /\
(((A:form->bool) |-- (p:form) <-> (q:form)) =
 ((A:form->bool) |--
  ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
 ((A:form->bool) |-- ((p:form) <-> (q:form)) --> (False:form)) =
 ((A:form->bool) |--
  ((p:form) --> (q:form)) && ((q:form) --> (p:form)) --> (False:form))) /\
(((A:form->bool) |-- (?? :num->form->form) (x:num) (p:form)) =
 ((A:form->bool) |--
  (Not:form->form)
  ((!! :num->form->form) (x:num) ((Not:form->form) (p:form)))) /\
 ((A:form->bool) |--
  (?? :num->form->form) (x:num) (p:form) --> (False:form)) =
 ((A:form->bool) |--
  (Not:form->form)
  ((!! :num->form->form) (x:num) ((Not:form->form) (p:form))) -->
  (False:form))) /\
(!(A:form->bool) (p:form).
     ((A:form->bool) |-- ((p:form) --> (False:form)) --> (False:form)) =
     ((A:form->bool) |-- (p:form))) [1] by exec_tactic "ACCEPT_TAC (let lemma0 =\n  MESON [imp_refl; imp_swap; modusponens; axiom_doubleneg]\n    (parse_term \"!A p. A |-- (p --> False) --> False <=> A |-- p\")\nand lemma1 =\n  MESON [iff_imp1; iff_imp2; modusponens; imp_trans]\n    (parse_term\n       \"A |-- p <-> q\\n    ==> (A |-- p <=> A |-- q) /\\\\ (A |-- p --> False <=> A |-- q --> False)\") in\nitlist ((o) ((o) CONJ (MATCH_MP lemma1)) SPEC_ALL)\n  [axiom_true; axiom_not; axiom_and; axiom_or; iff_def; axiom_exists] lemma0)";
|miz})
and false_imp = (Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:124:4:false_imp:0" {miz|parameter A be form->bool;
parameter p q be form;
((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form) (q :form)) (False :form)))))
 ((((|--) :(form->bool)->form->bool) (A :form->bool))
  ((((-->) :form->form->form)
    ((((-->) :form->form->form) (p :form)) (q :form))) (False :form)))) [1] by ACCEPT_TAC (MESON [imp_truefalse; modusponens]
  (parse_term "A |-- p /\\ A |-- q --> False ==> A |-- (p --> q) --> False"));
|miz})
and true_imp = (Miz3_inline.theorem "@binding:Arithmetic/sigmacomplete.ml:126:4:true_imp:0" {miz|parameter A be form->bool;
parameter p q be form;
((((==>) :bool->bool->bool)
  ((((\/) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form) (p :form)) (False :form))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool)) (q :form))))
 ((((|--) :(form->bool)->form->bool) (A :form->bool))
  ((((-->) :form->form->form) (p :form)) (q :form)))) [1] by ACCEPT_TAC (MESON [axiom_addimp; modusponens; ex_falso; imp_trans]
  (parse_term "A |-- p --> False \\/ A |-- q ==> A |-- p --> q"));
|miz});;

let CANONIZE_TAC =
  REWRITE_TAC[canonize_clauses; imp_refl] THEN
  REPEAT((MATCH_MP_TAC false_imp THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC true_imp THEN
         REWRITE_TAC[canonize_clauses; imp_refl]);;

let suc_inj_eq = Miz3_inline.prove
 (`!s t. {robinson} |-- Suc s === Suc t <-> s === t`,
  ("@binding:Arithmetic/sigmacomplete.ml:135:4:suc_inj_eq:0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((===) :term->term->form) ((Suc :term->term) (s :term)))
        ((Suc :term->term) (t :term))))
      ((((===) :term->term->form) (s :term)) (t :term)))))))) [1] by MESON_TAC [suc_inj'; axiom_funcong; imp_antisym];
|miz}));;

let suc_le_eq = Miz3_inline.prove
 (`!s t. {robinson} |-- Suc s <<= Suc t <-> s <<= t`,
  ("@binding:Arithmetic/sigmacomplete.ml:139:4:suc_le_eq:0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
        ((Suc :term->term) (t :term))))
      ((((<<=) :term->term->form) (s :term)) (t :term)))))))) [1]
proof
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((Suc :term->term)
       ((((++) :term->term->term)
         ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((===) :term->term->form)
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((Suc :term->term)
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [2]
    by REWRITE_TAC [axiom_eqrefl; add_suc'];
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((<->) :form->form->form)
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((===) :term->term->form)
      ((Suc :term->term)
       ((((++) :term->term->term)
         ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
     ((Suc :term->term)
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cong_eq),2;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [suc_inj_eq]),3;
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((<->) :form->form->form)
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((===) :term->term->form)
      ((((++) :term->term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
       ((V :num->term)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC iff_trans (parse_term "Suc(V 0 ++ V 2) === Suc(V 1)")),4;
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((<->) :form->form->form)
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((===) :term->term->form)
        ((((++) :term->term->term)
          ((Suc :term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((===) :term->term->form)
       ((((++) :term->term->term)
         ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC exiff),5;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((===) :term->term->form)
          ((((++) :term->term->term)
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((Suc :term->term)
          ((V :num->term)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((((<<=) :term->term->form)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((===) :term->term->form)
        ((((++) :term->term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [itlist spec_rule [parse_term "V 1"; parse_term "V 0"] le_def]),6;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((===) :term->term->form)
          ((((++) :term->term->term)
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((Suc :term->term)
          ((V :num->term)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((<<=) :term->term->form)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [iff_sym]),7;
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((<->) :form->form->form)
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((===) :term->term->form)
        ((((++) :term->term->term)
          ((Suc :term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
    ((((<<=) :term->term->form)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC iff_trans (parse_term "??2 (V 0 ++ V 2 === V 1)")),8;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
     ((((<<=) :term->term->form)
       ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [itlist spec_rule [parse_term "Suc(V 1)"; parse_term "Suc(V 0)"] le_def]),9;
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((<->) :form->form->form)
     ((((<<=) :term->term->form)
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((<<=) :term->term->form)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC iff_trans (parse_term "??2 (Suc(V 0) ++ V 2 === Suc(V 1))")),10;
qed by MIZ3_HOL_BRANCHES [] 1 (gens_tac [0; 1]),11;
|miz}));;

let le_iff_lt = Miz3_inline.prove
 (`!s t. {robinson} |-- s <<= t <-> s << Suc t`,
  ("@binding:Arithmetic/sigmacomplete.ml:152:4:le_iff_lt:0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form) (s :term)) (t :term)))
      ((((<<) :term->term->form) (s :term))
       ((Suc :term->term) (t :term))))))))) [1]
proof
  let s t be term;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
        ((Suc :term->term) (t :term))))
      ((((<<=) :term->term->form) (s :term)) (t :term)))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((((<<) :term->term->form) (s :term))
       ((Suc :term->term) (t :term))))
     ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
      ((Suc :term->term) (t :term)))))) [2]
    by REWRITE_TAC [suc_le_eq; lt_def'];
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form) (s :term)) (t :term)))
      ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
       ((Suc :term->term) (t :term))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<->) :form->form->form)
      ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
       ((Suc :term->term) (t :term))))
     ((((<<) :term->term->form) (s :term))
      ((Suc :term->term) (t :term)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [iff_sym]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC iff_trans (parse_term "Suc s <<= Suc t")),3;
|miz}));;

let suc_lt_eq = Miz3_inline.prove
 (`!s t. {robinson} |-- Suc s << Suc t <-> s << t`,
  ("@binding:Arithmetic/sigmacomplete.ml:158:4:suc_lt_eq:0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<) :term->term->form) ((Suc :term->term) (s :term)))
        ((Suc :term->term) (t :term))))
      ((((<<) :term->term->form) (s :term)) (t :term)))))))) [1] by MESON_TAC [iff_sym; iff_trans; le_iff_lt; lt_def'];
|miz}));;

let not_suc_eq_0 = Miz3_inline.prove
 (`!t. {robinson} |-- Suc t === Z --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:162:4:not_suc_eq_0:0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((-->) :form->form->form)
     ((((===) :term->term->form) ((Suc :term->term) (t :term)))
      (Z :term))) (False :form))))) [1]
proof
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((===) :term->term->form)
     ((Suc :term->term)
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((Suc :term->term)
     ((V :num->term)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [2]
    by REWRITE_TAC [axiom_eqrefl];
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   (((formsubst :(num->term)->form->form)
     ((((|=>) :num->term->num->term) ((NUMERAL :num->num) (_0 :num)))
      ((V :num->term)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((===) :term->term->form)
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((Suc :term->term)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (RAND_CONV FORMSUBST_CONV)),2;
  (((?) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((formsubst :(num->term)->form->form)
       ((((|=>) :num->term->num->term) ((NUMERAL :num->num) (_0 :num)))
        (t :term)))
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "V 1")),3;
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   (((?? :num->form->form) ((NUMERAL :num->num) (_0 :num)))
    ((((===) :term->term->form)
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((Suc :term->term)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC exists_intro),4;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((?? :num->form->form) ((NUMERAL :num->num) (_0 :num)))
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((Suc :term->term)
        ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((Not :form->form)
     ((((===) :term->term->form)
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      (Z :term))))) [6] from MESON_TAC
  [iff_imp2; modusponens; spec_rule (parse_term "Suc(V 1)") num_cases];
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((Not :form->form)
    ((((===) :term->term->form)
      ((Suc :term->term)
       ((V :num->term)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (Z :term)))) [7] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "{robinson} |-- ?? 0 (Suc(V 1) === Suc(V 0))")
  MP_TAC),5,6;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((Not :form->form)
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (Z :term)))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((-->) :form->form->form)
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((V :num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (Z :term))) (False :form)))) [8]
    from REWRITE_TAC [canonize_clauses];
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((-->) :form->form->form)
     ((((===) :term->term->form)
       ((Suc :term->term)
        ((V :num->term)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      (Z :term))) (False :form))) [9]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "{robinson} |-- Not(Suc(V 1) === Z)") MP_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (gen_tac 1),9;
|miz}));;

let not_suc_le_0 = Miz3_inline.prove
 (`!t. {robinson} |-- Suc t <<= Z --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:172:4:not_suc_le_0:0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((-->) :form->form->form)
     ((((<<=) :term->term->form) ((Suc :term->term) (t :term)))
      (Z :term))) (False :form))))) [1]
proof
  (((!) :(term->bool)->bool)
   (\(s :term).
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
        (Z :term))) (False :form))))) [2]
  proof
    let s be term;
    ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
    (EMPTY :form->bool)))
    ((((===) :term->term->form)
    ((((++) :term->term->term)
     ((Suc :term->term)
      ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
    ((V :num->term)
     ((NUMERAL :num->num)
      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((Suc :term->term)
    ((((++) :term->term->term)
     ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
    ((V :num->term)
     ((NUMERAL :num->num)
      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))) [3]
      by REWRITE_TAC [add_suc'];
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((Suc :term->term)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((===) :term->term->form) (Z :term)) (Z :term)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [axiom_eqrefl]),3;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (Z :term)))
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (Z :term)))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC cong_eq),4;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (Z :term)))
      ((((===) :term->term->form)
        ((Suc :term->term)
         ((((++) :term->term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (Z :term)))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC iff_imp1),5;
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((-->) :form->form->form)
         ((((===) :term->term->form)
           ((((++) :term->term->term)
             ((Suc :term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (Z :term)))
        ((((===) :term->term->form)
          ((Suc :term->term)
           ((((++) :term->term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (Z :term)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((===) :term->term->form)
          ((Suc :term->term)
           ((((++) :term->term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (Z :term))) (False :form)))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [not_suc_eq_0]),6;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (Z :term))) (False :form))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC imp_trans (parse_term "Suc(V 0 ++ V 2) === Z")),7;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((!! :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((-->) :form->form->form)
        ((((===) :term->term->form)
          ((((++) :term->term->term)
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (Z :term))) (False :form)))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC gen),8;
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       (((!! :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((-->) :form->form->form)
          ((((===) :term->term->form)
            ((((++) :term->term->term)
              ((Suc :term->term)
               ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (Z :term))) (False :form)))))
     (((~) :bool->bool)
      ((((IN) :num->(num->bool)->bool)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((FV :form->num->bool) (False :form))))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; NOT_IN_EMPTY]),9;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((===) :term->term->form)
          ((((++) :term->term->term)
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (Z :term)))) (False :form))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ichoose),10;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<->) :form->form->form)
       ((((<<=) :term->term->form)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num))))) (Z :term)))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (Z :term))))) [12]
      from ACCEPT_TAC (itlist spec_rule [parse_term "Z"; parse_term "Suc(V 0)"] le_def);
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((<<=) :term->term->form)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num))))) (Z :term)))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term)
           ((Suc :term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (Z :term))))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC iff_imp1),12;
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((-->) :form->form->form)
         (((?? :num->form->form)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((===) :term->term->form)
            ((((++) :term->term->term)
              ((Suc :term->term)
               ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (Z :term)))) (False :form))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form)
          ((Suc :term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
         (Z :term))) (False :form)))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)),13;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((<<=) :term->term->form)
         ((Suc :term->term)
          ((V :num->term) ((NUMERAL :num->num) (_0 :num))))) (Z :term)))
      (False :form))) [15] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term "{robinson} |-- ?? 2 (Suc (V 0) ++ V 2 === Z) --> False")
  MP_TAC),11,14;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form)
          ((Suc :term->term)
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
         (Z :term))) (False :form)))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC gen),15;
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       (((!! :num->form->form) ((NUMERAL :num->num) (_0 :num)))
        ((((-->) :form->form->form)
          ((((<<=) :term->term->form)
            ((Suc :term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
           (Z :term))) (False :form)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form) ((Suc :term->term) (s :term)))
         (Z :term))) (False :form)))) [17]
      from DISCH_THEN ((o) ACCEPT_TAC (spec_rule (parse_term "s:term")));
  qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "{robinson} |-- !!0 (Suc(V 0) <<= Z --> False)")
  MP_TAC),16,17;
qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "s:term")),2;
|miz}));;

let not_lt_0 = Miz3_inline.prove
 (`!t. {robinson} |-- t << Z --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:190:4:not_lt_0:0", {miz|(((!) :(term->bool)->bool)
 (\(t :term).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((-->) :form->form->form)
     ((((<<) :term->term->form) (t :term)) (Z :term))) (False :form))))) [1] by MESON_TAC [not_suc_le_0; lt_def'; imp_trans; iff_imp1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Evaluation of atoms built from numerals by proof.                         *)
(* ------------------------------------------------------------------------- *)

let add_0_right = Miz3_inline.prove
 (`!n. {robinson} |-- numeral n ++ Z === numeral n`,
  ("@binding:Arithmetic/sigmacomplete.ml:198:4:add_0_right:0", {miz|(((!) :(num->bool)->bool)
 (\(n :num).
  ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
   ((((===) :term->term->form)
     ((((++) :term->term->term) ((numeral :num->term) (n :num)))
      (Z :term))) ((numeral :num->term) (n :num)))))) [1]
proof
  let n be num;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((numeral :num->term) (n :num)))
        ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
      ((numeral :num->term)
       ((((+) :num->num->num) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((===) :term->term->form)
      ((((++) :term->term->term) ((numeral :num->term) (n :num)))
       (Z :term))) ((numeral :num->term) (n :num))))) [2]
    by REWRITE_TAC [numeral; ADD_CLAUSES];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPECL [parse_term "n:num"; parse_term "0"] SIGMA1_COMPLETE_ADD)),2;
|miz}));;

let ATOM_EQ_FALSE = Miz3_inline.prove
 (`!m n. ~(m = n) ==> {robinson} |-- numeral m === numeral n --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:203:4:ATOM_EQ_FALSE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool) ((((=) :num->num->bool) (m :num)) (n :num))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((===) :term->term->form) ((numeral :num->term) (m :num)))
         ((numeral :num->term) (n :num)))) (False :form)))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(num->bool)->bool)
     (\(n' :num).
      ((((=) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n' :num)) (n :num))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((===) :term->term->form)
              ((numeral :num->term) (n' :num)))
             ((numeral :num->term) (n :num)))) (False :form)))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num)) (n' :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) ((numeral :num->term) (n :num)))
            ((numeral :num->term) (n' :num)))) (False :form))))))))) [2]
    by MESON_TAC [eq_sym; imp_trans];
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) (n :num))
       ((NUMERAL :num->num) (_0 :num))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         (n :num))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((-->) :form->form->form)
         ((((===) :term->term->form)
           ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
          ((numeral :num->term) (n :num)))) (False :form))))))) [3]
    from REWRITE_TAC [CONJUNCT1 LT];
  (((!) :(num->bool)->bool)
   (\(n' :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (n :num)) (n' :num)))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n' :num)) (n :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form)
               ((numeral :num->term) (n' :num)))
              ((numeral :num->term) (n :num)))) (False :form))))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (n' :num))))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
            (n :num))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((===) :term->term->form)
              ((numeral :num->term) ((SUC :num->num) (n' :num))))
             ((numeral :num->term) (n :num)))) (False :form)))))))))) [4]
  proof
    let n' be num;
    assume (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (n' :num)))
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (n' :num)) (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form)
                    ((numeral :num->term) (n' :num)))
                   ((numeral :num->term) (n :num)))) (False :form))))))) [5];
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       ((SUC :num->num) (n' :num))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
         ((NUMERAL :num->num) (_0 :num)))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((-->) :form->form->form)
         ((((===) :term->term->form)
           ((numeral :num->term) ((SUC :num->num) (n' :num))))
          ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
        (False :form))))) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [numeral; not_suc_eq_0; LT_SUC; SUC_INJ]),5;
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (n :num))
           ((SUC :num->num) (n' :num))))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
             (n :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form)
               ((numeral :num->term) ((SUC :num->num) (n' :num))))
              ((numeral :num->term) (n :num)))) (False :form))))))
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
          ((SUC :num->num) (n' :num))))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
            ((SUC :num->num) (n :num)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((===) :term->term->form)
              ((numeral :num->term) ((SUC :num->num) (n' :num))))
             ((numeral :num->term) ((SUC :num->num) (n :num)))))
           (False :form)))))))) [7]
    proof
      let n be num;
      assume ((((==>) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num))
                ((SUC :num->num) (n' :num))))
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
                  (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form)
                    ((numeral :num->term) ((SUC :num->num) (n' :num))))
                   ((numeral :num->term) (n :num)))) (False :form))))) [8];
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) (n' :num)))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n' :num)) (n :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form)
             ((Suc :term->term) ((numeral :num->term) (n' :num))))
            ((Suc :term->term) ((numeral :num->term) (n :num)))))
          (False :form))))) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [suc_inj_eq; imp_trans; iff_imp1; iff_imp2]),5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [numeral; not_suc_eq_0; LT_SUC; SUC_INJ]),5,8,9;
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (n' :num))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) ((SUC :num->num) (n' :num)))
           (n :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form)
             ((numeral :num->term) ((SUC :num->num) (n' :num))))
            ((numeral :num->term) (n :num)))) (False :form))))))) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJUNCT1 LT]),5,10;
  (((!) :(num->bool)->bool)
   (\(n' :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) (n' :num)))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n' :num)) (n :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form)
             ((numeral :num->term) (n' :num)))
            ((numeral :num->term) (n :num)))) (False :form))))))))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(num->bool)->bool)
     (\(n' :num).
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) (n' :num)))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n' :num)) (n :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((===) :term->term->form)
             ((numeral :num->term) (n' :num)))
            ((numeral :num->term) (n :num)))) (False :form))))))))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),11;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(num->bool)->bool)
       (\(n' :num).
        ((((=) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n' :num)) (n :num))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form)
              ((((===) :term->term->form)
                ((numeral :num->term) (n' :num)))
               ((numeral :num->term) (n :num)))) (False :form)))))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num)) (n' :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form)
               ((numeral :num->term) (n :num)))
              ((numeral :num->term) (n' :num)))) (False :form))))))))))
   (((!) :(num->bool)->bool)
    (\(n :num).
     (((!) :(num->bool)->bool)
      (\(n' :num).
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) (n :num)) (n' :num)))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n' :num)) (n :num))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((===) :term->term->form)
              ((numeral :num->term) (n' :num)))
             ((numeral :num->term) (n :num)))) (False :form)))))))))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,12;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool) ((((=) :num->num->bool) (n :num)) (n :num))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((-->) :form->form->form)
          ((((===) :term->term->form) ((numeral :num->term) (n :num)))
           ((numeral :num->term) (n :num)))) (False :form)))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       (((!) :(num->bool)->bool)
        (\(n' :num).
         ((((=) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n' :num)) (n :num))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((-->) :form->form->form)
               ((((===) :term->term->form)
                 ((numeral :num->term) (n' :num)))
                ((numeral :num->term) (n :num)))) (False :form)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num)) (n' :num))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form)
              ((((===) :term->term->form)
                ((numeral :num->term) (n :num)))
               ((numeral :num->term) (n' :num)))) (False :form))))))))))
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(num->bool)->bool)
       (\(n' :num).
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (n :num)) (n' :num)))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n' :num)) (n :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form)
               ((numeral :num->term) (n' :num)))
              ((numeral :num->term) (n :num)))) (False :form))))))))))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),13;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(num->bool)->bool)
     (\(m :num).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool) ((((=) :num->num->bool) (m :num)) (n :num))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((-->) :form->form->form)
          ((((===) :term->term->form) ((numeral :num->term) (m :num)))
           ((numeral :num->term) (n :num)))) (False :form)))))))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WLOG_LT),14;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),15;
|miz}));;

let ATOM_LE_FALSE = Miz3_inline.prove
 (`!m n. n < m ==> {robinson} |-- numeral m <<= numeral n --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:213:4:ATOM_LE_FALSE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) (n :num)) (m :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
         ((numeral :num->term) (n :num)))) (False :form)))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) (n :num))
       ((NUMERAL :num->num) (_0 :num))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form)
          ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
         ((numeral :num->term) (n :num)))) (False :form)))))) [2]
    by REWRITE_TAC [CONJUNCT1 LT];
  (((!) :(num->bool)->bool)
   (\(m :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (n :num)) (m :num)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((<<=) :term->term->form)
              ((numeral :num->term) (m :num)))
             ((numeral :num->term) (n :num)))) (False :form)))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (m :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((<<=) :term->term->form)
             ((numeral :num->term) ((SUC :num->num) (m :num))))
            ((numeral :num->term) (n :num)))) (False :form))))))))) [3]
  proof
    let m be num;
    assume (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (m :num)))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((-->) :form->form->form)
                 ((((<<=) :term->term->form)
                   ((numeral :num->term) (m :num)))
                  ((numeral :num->term) (n :num)))) (False :form)))))) [4];
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       ((SUC :num->num) (m :num))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form)
          ((numeral :num->term) ((SUC :num->num) (m :num))))
         ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
       (False :form)))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [numeral; not_suc_le_0; LT_SUC]),4;
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (m :num))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((((<<=) :term->term->form)
              ((numeral :num->term) ((SUC :num->num) (m :num))))
             ((numeral :num->term) (n :num)))) (False :form)))))
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
          ((SUC :num->num) (m :num))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           ((((<<=) :term->term->form)
             ((numeral :num->term) ((SUC :num->num) (m :num))))
            ((numeral :num->term) ((SUC :num->num) (n :num)))))
          (False :form))))))) [6]
    proof
      let n be num;
      assume ((((==>) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num))
                ((SUC :num->num) (m :num))))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((-->) :form->form->form)
                 ((((<<=) :term->term->form)
                   ((numeral :num->term) ((SUC :num->num) (m :num))))
                  ((numeral :num->term) (n :num)))) (False :form)))) [7];
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) (m :num)))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((-->) :form->form->form)
          ((((<<=) :term->term->form)
            ((Suc :term->term) ((numeral :num->term) (m :num))))
           ((Suc :term->term) ((numeral :num->term) (n :num)))))
         (False :form)))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [suc_le_eq; imp_trans; iff_imp1; iff_imp2]),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [numeral; not_suc_le_0; LT_SUC]),4,7,8;
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (m :num))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((-->) :form->form->form)
          ((((<<=) :term->term->form)
            ((numeral :num->term) ((SUC :num->num) (m :num))))
           ((numeral :num->term) (n :num)))) (False :form)))))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJUNCT1 LT]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ATOM_LT_FALSE = Miz3_inline.prove
 (`!m n. n <= m ==> {robinson} |-- numeral m << numeral n --> False`,
  ("@binding:Arithmetic/sigmacomplete.ml:219:4:ATOM_LT_FALSE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<=) :num->num->bool) (n :num)) (m :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((-->) :form->form->form)
        ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
         ((numeral :num->term) (n :num)))) (False :form)))))))) [1]
proof
  let m n be num;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((<<=) :term->term->form)
         ((Suc :term->term) ((numeral :num->term) (m :num))))
        ((numeral :num->term) (n :num)))) (False :form))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((-->) :form->form->form)
      ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num)))) (False :form)))) [2]
    by ASM_MESON_TAC [lt_def'; imp_trans; iff_imp1; iff_imp2];
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       ((((<<=) :term->term->form)
         ((numeral :num->term) ((SUC :num->num) (m :num))))
        ((numeral :num->term) (n :num)))) (False :form))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((-->) :form->form->form)
      ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num)))) (False :form)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [numeral]),2;
  ((((==>) :bool->bool->bool)
    ((((<) :num->num->bool) (n :num)) ((SUC :num->num) (m :num))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((-->) :form->form->form)
      ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num)))) (False :form)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ATOM_LE_FALSE))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM LT_SUC_LE]),4;
|miz}));;

let ATOM_EQ_TRUE = Miz3_inline.prove
 (`!m n. m = n ==> {robinson} |-- numeral m === numeral n`,
  ("@binding:Arithmetic/sigmacomplete.ml:226:4:ATOM_EQ_TRUE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) (m :num)) (n :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((===) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num))))))))) [1] by MESON_TAC [axiom_eqrefl];
|miz}));;

let ATOM_LE_TRUE = Miz3_inline.prove
 (`!m n. m <= n ==> {robinson} |-- numeral m <<= numeral n`,
  ("@binding:Arithmetic/sigmacomplete.ml:230:4:ATOM_LE_TRUE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<=) :num->num->bool) (m :num)) (n :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(m :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
        ((numeral :num->term)
         ((((+) :num->num->num) (m :num)) (n :num))))))))) [2]
  proof
    let m n be num;
    ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
     (EMPTY :form->bool)))
    ((((<->) :form->form->form)
     ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
      ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num)))))
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((numeral :num->term) (m :num)))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num))))))))
    ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
    (EMPTY :form->bool)))
    ((((-->) :form->form->form)
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((numeral :num->term) (m :num)))
        ((V :num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num))))))
    ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
    ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num))))))) [3]
      by MESON_TAC [iff_imp2];
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((-->) :form->form->form)
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((===) :term->term->form)
          ((((++) :term->term->term) ((numeral :num->term) (m :num)))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((numeral :num->term)
          ((((+) :num->num->num) (m :num)) (n :num))))))
      ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term)
        ((((+) :num->num->num) (m :num)) (n :num)))))) [4] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (itlist spec_rule [parse_term "numeral(m + n)"; parse_term "numeral m"]
     le_def)),3;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form)
       ((((++) :term->term->term) ((numeral :num->term) (m :num)))
        ((numeral :num->term) (n :num))))
      ((numeral :num->term) ((((+) :num->num->num) (m :num)) (n :num))))) [5]
      from REWRITE_TAC [SIGMA1_COMPLETE_ADD];
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((formsubst :(num->term)->form->form)
       ((((|=>) :num->term->num->term)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((numeral :num->term) (n :num))))
      ((((===) :term->term->form)
        ((((++) :term->term->term) ((numeral :num->term) (m :num)))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((numeral :num->term)
        ((((+) :num->num->num) (m :num)) (n :num)))))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (RAND_CONV FORMSUBST_CONV)),5;
    (((?) :(term->bool)->bool)
     (\(t :term).
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (t :term)))
        ((((===) :term->term->form)
          ((((++) :term->term->term) ((numeral :num->term) (m :num)))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((numeral :num->term)
          ((((+) :num->num->num) (m :num)) (n :num)))))))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "numeral n")),6;
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((===) :term->term->form)
        ((((++) :term->term->term) ((numeral :num->term) (m :num)))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((numeral :num->term)
        ((((+) :num->num->num) (m :num)) (n :num)))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC exists_intro),7;
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((-->) :form->form->form)
         (((?? :num->form->form)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((===) :term->term->form)
            ((((++) :term->term->term) ((numeral :num->term) (m :num)))
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((numeral :num->term)
            ((((+) :num->num->num) (m :num)) (n :num))))))
        ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
         ((numeral :num->term)
          ((((+) :num->num->num) (m :num)) (n :num)))))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((===) :term->term->form)
         ((((++) :term->term->term) ((numeral :num->term) (m :num)))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((numeral :num->term)
         ((((+) :num->num->num) (m :num)) (n :num))))))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,8;
    (((?) :(form->bool)->bool)
     (\(p :form).
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form) (p :form))
          ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
           ((numeral :num->term)
            ((((+) :num->num->num) (m :num)) (n :num)))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool))) (p :form))))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "?? 2 (numeral m ++ V 2 === numeral(m + n))")),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC modusponens),10;
  ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
          ((numeral :num->term)
           ((((+) :num->num->num) (m :num)) (n :num))))))))))
   (((!) :(num->bool)->bool)
    (\(m :num).
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool) (m :num)) (n :num)))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((<<=) :term->term->form) ((numeral :num->term) (m :num)))
          ((numeral :num->term) (n :num)))))))))) [11]
    from MESON_TAC [LE_EXISTS];
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!m n. {robinson} |-- numeral m <<= numeral(m + n)")
  MP_TAC),2,11;
|miz}));;

let ATOM_LT_TRUE = Miz3_inline.prove
 (`!m n. m < n ==> {robinson} |-- numeral m << numeral n`,
  ("@binding:Arithmetic/sigmacomplete.ml:243:4:ATOM_LT_TRUE:0", {miz|(((!) :(num->bool)->bool)
 (\(m :num).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<) :num->num->bool) (m :num)) (n :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
       ((numeral :num->term) (n :num))))))))) [1]
proof
  let m n be num;
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<<=) :term->term->form)
       ((Suc :term->term) ((numeral :num->term) (m :num))))
      ((numeral :num->term) (n :num)))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
     ((numeral :num->term) (n :num))))) [2]
    by ASM_MESON_TAC [lt_def'; modusponens; iff_imp1; iff_imp2];
  ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((<<=) :term->term->form)
       ((numeral :num->term) ((SUC :num->num) (m :num))))
      ((numeral :num->term) (n :num)))))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
     ((numeral :num->term) (n :num))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [numeral]),2;
  ((((==>) :bool->bool->bool)
    ((((<=) :num->num->bool) ((SUC :num->num) (m :num))) (n :num)))
   ((((|--) :(form->bool)->form->bool)
     ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
      (EMPTY :form->bool)))
    ((((<<) :term->term->form) ((numeral :num->term) (m :num)))
     ((numeral :num->term) (n :num))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ATOM_LE_TRUE))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM LE_SUC_LT]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A kind of case analysis rule; might make it induction in case of PA.      *)
(* ------------------------------------------------------------------------- *)

let FORMSUBST_FORMSUBST_SAME_NONE = Miz3_inline.prove
 (`!s t x p.
        FVT t = {x} /\ FVT s = {}
        ==> formsubst (x |=> s) (formsubst (x |=> t) p) =
            formsubst (x |=> termsubst (x |=> s) t) p`,
  ("@binding:Arithmetic/sigmacomplete.ml:254:4:FORMSUBST_FORMSUBST_SAME_NONE:0", {miz|forall s t x p.
    FVT t = {x} /\ FVT s = {}
    ==> formsubst (x |=> s) (formsubst (x |=> t) p) =
        formsubst (x |=> termsubst (x |=> s) t) p
proof
  forall s t x.
      FVT t = {x} /\ FVT s = {}
      ==> (forall p.
               formsubst (x |=> s) (formsubst (x |=> t) p) =
               formsubst (x |=> termsubst (x |=> s) t) p) [sufficient]
  proof
    let s t be term;
    let x be num;
    assume FVT t = {x} /\ FVT s = {} [hyp];
    forall y. safe_for y (x |=> termsubst (x |=> s) t) [fact]
    proof
      let y be num;
    qed by (REWRITE_TAC [SAFE_FOR_ASSIGN; TERMSUBST_FVT; ASSIGN] THEN ASM SET_TAC [FVT]), hyp;
    ((forall a0 a1.
          termsubst (x |=> s) (termsubst (x |=> t) a0) ===
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 ===
          termsubst (x |=> termsubst (x |=> s) t) a1) /\
     (forall a0 a1.
          termsubst (x |=> s) (termsubst (x |=> t) a0) <<
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 <<
          termsubst (x |=> termsubst (x |=> s) t) a1) /\
     (forall a0 a1.
          termsubst (x |=> s) (termsubst (x |=> t) a0) <<=
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 <<=
          termsubst (x |=> termsubst (x |=> s) t) a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> !! a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             !! a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> ?? a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             ?? a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) [sufficient5]
    proof
      thus (forall a0 a1.
           termsubst (x |=> s) (termsubst (x |=> t) a0) ===
           termsubst (x |=> s) (termsubst (x |=> t) a1) =
           termsubst (x |=> termsubst (x |=> s) t) a0 ===
           termsubst (x |=> termsubst (x |=> s) t) a1) /\
      (forall a0 a1.
           termsubst (x |=> s) (termsubst (x |=> t) a0) <<
           termsubst (x |=> s) (termsubst (x |=> t) a1) =
           termsubst (x |=> termsubst (x |=> s) t) a0 <<
           termsubst (x |=> termsubst (x |=> s) t) a1) /\
      (forall a0 a1.
           termsubst (x |=> s) (termsubst (x |=> t) a0) <<=
           termsubst (x |=> s) (termsubst (x |=> t) a1) =
           termsubst (x |=> termsubst (x |=> s) t) a0 <<=
           termsubst (x |=> termsubst (x |=> s) t) a1)
      proof
        now [branch]
          let a0 a1 be term;
          thus termsubst (x |=> s) (termsubst (x |=> t) a0) ===
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 ===
          termsubst (x |=> termsubst (x |=> s) t) a1
          proof
            termsubst (x |=> s) (termsubst (x |=> t) a0) =
            termsubst (x |=> termsubst (x |=> s) t) a0 [first]
            proof
              now [sufficient12]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient13]
                  proof
                    cases;
                    suppose y = x [case_hyp];
                    qed by REWRITE_TAC, case_hyp;
                    suppose ~(y = x) [case_hyp2];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp2;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient13;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient11] by X_GEN_TAC `y:num`, hyp, fact, sufficient12;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient10] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient11;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient9] by AP_TERM_TAC, sufficient10;
              termsubst (termsubst (x |=> s) o (x |=> t)) a0 =
              termsubst (x |=> termsubst (x |=> s) t) a0 [sufficient8] by AP_THM_TAC, hyp, fact, sufficient9;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient8;
            termsubst (x |=> s) (termsubst (x |=> t) a1) =
            termsubst (x |=> termsubst (x |=> s) t) a1 [second]
            proof
              now [sufficient18]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient19]
                  proof
                    cases;
                    suppose y = x [case_hyp3];
                    qed by REWRITE_TAC, case_hyp3;
                    suppose ~(y = x) [case_hyp4];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp4;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient19;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient17] by X_GEN_TAC `y:num`, hyp, fact, sufficient18;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient16] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient17;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient15] by AP_TERM_TAC, sufficient16;
              termsubst (termsubst (x |=> s) o (x |=> t)) a1 =
              termsubst (x |=> termsubst (x |=> s) t) a1 [sufficient14] by AP_THM_TAC, hyp, fact, sufficient15;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient14;
          qed by BINOP_TAC, hyp, fact, first, second;
        end;
        now [branch2]
          let a0 a1 be term;
          thus termsubst (x |=> s) (termsubst (x |=> t) a0) <<
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 <<
          termsubst (x |=> termsubst (x |=> s) t) a1
          proof
            termsubst (x |=> s) (termsubst (x |=> t) a0) =
            termsubst (x |=> termsubst (x |=> s) t) a0 [first2]
            proof
              now [sufficient24]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient25]
                  proof
                    cases;
                    suppose y = x [case_hyp5];
                    qed by REWRITE_TAC, case_hyp5;
                    suppose ~(y = x) [case_hyp6];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp6;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient25;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient23] by X_GEN_TAC `y:num`, hyp, fact, sufficient24;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient22] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient23;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient21] by AP_TERM_TAC, sufficient22;
              termsubst (termsubst (x |=> s) o (x |=> t)) a0 =
              termsubst (x |=> termsubst (x |=> s) t) a0 [sufficient20] by AP_THM_TAC, hyp, fact, sufficient21;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient20;
            termsubst (x |=> s) (termsubst (x |=> t) a1) =
            termsubst (x |=> termsubst (x |=> s) t) a1 [second2]
            proof
              now [sufficient30]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient31]
                  proof
                    cases;
                    suppose y = x [case_hyp7];
                    qed by REWRITE_TAC, case_hyp7;
                    suppose ~(y = x) [case_hyp8];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp8;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient31;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient29] by X_GEN_TAC `y:num`, hyp, fact, sufficient30;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient28] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient29;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient27] by AP_TERM_TAC, sufficient28;
              termsubst (termsubst (x |=> s) o (x |=> t)) a1 =
              termsubst (x |=> termsubst (x |=> s) t) a1 [sufficient26] by AP_THM_TAC, hyp, fact, sufficient27;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient26;
          qed by BINOP_TAC, hyp, fact, first2, second2;
        end;
        now [branch3]
          let a0 a1 be term;
          thus termsubst (x |=> s) (termsubst (x |=> t) a0) <<=
          termsubst (x |=> s) (termsubst (x |=> t) a1) =
          termsubst (x |=> termsubst (x |=> s) t) a0 <<=
          termsubst (x |=> termsubst (x |=> s) t) a1
          proof
            termsubst (x |=> s) (termsubst (x |=> t) a0) =
            termsubst (x |=> termsubst (x |=> s) t) a0 [first3]
            proof
              now [sufficient36]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient37]
                  proof
                    cases;
                    suppose y = x [case_hyp9];
                    qed by REWRITE_TAC, case_hyp9;
                    suppose ~(y = x) [case_hyp10];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp10;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient37;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient35] by X_GEN_TAC `y:num`, hyp, fact, sufficient36;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient34] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient35;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient33] by AP_TERM_TAC, sufficient34;
              termsubst (termsubst (x |=> s) o (x |=> t)) a0 =
              termsubst (x |=> termsubst (x |=> s) t) a0 [sufficient32] by AP_THM_TAC, hyp, fact, sufficient33;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient32;
            termsubst (x |=> s) (termsubst (x |=> t) a1) =
            termsubst (x |=> termsubst (x |=> s) t) a1 [second3]
            proof
              now [sufficient42]
                let y be num;
                thus termsubst (x |=> s) ((x |=> t) y) = (x |=> termsubst (x |=> s) t) y
                proof
                  termsubst (x |=> s) (if y = x then t else V y) =
                  (if y = x then termsubst (x |=> s) t else V y) [sufficient43]
                  proof
                    cases;
                    suppose y = x [case_hyp11];
                    qed by REWRITE_TAC, case_hyp11;
                    suppose ~(y = x) [case_hyp12];
                    qed by ASM_REWRITE_TAC [termsubst; ASSIGN], case_hyp12;
                  end;
                qed by REWRITE_TAC [ASSIGN], sufficient43;
              end;
              forall x'.
                  termsubst (x |=> s) ((x |=> t) x') =
                  (x |=> termsubst (x |=> s) t) x' [sufficient41] by X_GEN_TAC `y:num`, hyp, fact, sufficient42;
              termsubst (x |=> s) o (x |=> t) = x |=> termsubst (x |=> s) t [sufficient40] by REWRITE_TAC [o_DEF; FUN_EQ_THM], sufficient41;
              termsubst (termsubst (x |=> s) o (x |=> t)) =
              termsubst (x |=> termsubst (x |=> s) t) [sufficient39] by AP_TERM_TAC, sufficient40;
              termsubst (termsubst (x |=> s) o (x |=> t)) a1 =
              termsubst (x |=> termsubst (x |=> s) t) a1 [sufficient38] by AP_THM_TAC, hyp, fact, sufficient39;
            qed by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient38;
          qed by BINOP_TAC, hyp, fact, first3, second3;
        end;
      qed by REPEAT STRIP_TAC, hyp, fact, branch, branch2, branch3;
      thus (forall a0 a1.
           formsubst (x |=> s) (formsubst (x |=> t) a1) =
           formsubst (x |=> termsubst (x |=> s) t) a1
           ==> !! a0
               (formsubst ((a0 |-> V a0) (x |=> s))
               (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
               !! a0
               (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) /\
      (forall a0 a1.
           formsubst (x |=> s) (formsubst (x |=> t) a1) =
           formsubst (x |=> termsubst (x |=> s) t) a1
           ==> ?? a0
               (formsubst ((a0 |-> V a0) (x |=> s))
               (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
               ?? a0
               (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1))
      proof
        thus forall a0 a1.
            formsubst (x |=> s) (formsubst (x |=> t) a1) =
            formsubst (x |=> termsubst (x |=> s) t) a1
            ==> !! a0
                (formsubst ((a0 |-> V a0) (x |=> s))
                (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
                !! a0
                (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)
        proof
          now [sufficient7]
            let y be num;
            let p be form;
            thus formsubst (x |=> s) (formsubst (x |=> t) p) =
            formsubst (x |=> termsubst (x |=> s) t) p
            ==> !! y
                (formsubst ((y |-> V y) (x |=> s))
                (formsubst ((y |-> V y) (x |=> t)) p)) =
                !! y (formsubst ((y |-> V y) (x |=> termsubst (x |=> s) t)) p)
            proof
              assume formsubst (x |=> s) (formsubst (x |=> t) p) =
              formsubst (x |=> termsubst (x |=> s) t) p [hyp3];
            qed by thenl_ (ASM_CASES_TAC `y:num = x`)
              [then_ (ASM_REWRITE_TAC [assign; VALMOD_VALMOD_BASIC])
                 (SIMP_TAC [VALMOD_TRIVIAL; FORMSUBST_TRIV]);
              then_
                (then_
                   (then_
                      (SUBGOAL_THEN `!u. (y |-> V y) (x |=> u) = (x |=> u)`
                         (fun th -> ASM_REWRITE_TAC [th])) GEN_TAC)
                   (MATCH_MP_TAC VALMOD_TRIVIAL)) (ASM_REWRITE_TAC [ASSIGN])], hyp, fact, hyp3;
          end;
        qed by MAP_EVERY X_GEN_TAC [`y:num`; `p:form`], hyp, fact, sufficient7;
        thus forall a0 a1.
            formsubst (x |=> s) (formsubst (x |=> t) a1) =
            formsubst (x |=> termsubst (x |=> s) t) a1
            ==> ?? a0
                (formsubst ((a0 |-> V a0) (x |=> s))
                (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
                ?? a0
                (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)
        proof
          now [sufficient6]
            let y be num;
            let p be form;
            thus formsubst (x |=> s) (formsubst (x |=> t) p) =
            formsubst (x |=> termsubst (x |=> s) t) p
            ==> ?? y
                (formsubst ((y |-> V y) (x |=> s))
                (formsubst ((y |-> V y) (x |=> t)) p)) =
                ?? y (formsubst ((y |-> V y) (x |=> termsubst (x |=> s) t)) p)
            proof
              assume formsubst (x |=> s) (formsubst (x |=> t) p) =
              formsubst (x |=> termsubst (x |=> s) t) p [hyp2];
            qed by thenl_ (ASM_CASES_TAC `y:num = x`)
              [then_ (ASM_REWRITE_TAC [assign; VALMOD_VALMOD_BASIC])
                 (SIMP_TAC [VALMOD_TRIVIAL; FORMSUBST_TRIV]);
              then_
                (then_
                   (then_
                      (SUBGOAL_THEN `!u. (y |-> V y) (x |=> u) = (x |=> u)`
                         (fun th -> ASM_REWRITE_TAC [th])) GEN_TAC)
                   (MATCH_MP_TAC VALMOD_TRIVIAL)) (ASM_REWRITE_TAC [ASSIGN])], hyp, fact, hyp2;
          end;
        qed by MAP_EVERY X_GEN_TAC [`y:num`; `p:form`], hyp, fact, sufficient6;
      end;
    end;
    (forall a0 a1.
         termsubst (x |=> s) (termsubst (x |=> t) a0) ===
         termsubst (x |=> s) (termsubst (x |=> t) a1) =
         termsubst (x |=> termsubst (x |=> s) t) a0 ===
         termsubst (x |=> termsubst (x |=> s) t) a1) /\
    (forall a0 a1.
         termsubst (x |=> s) (termsubst (x |=> t) a0) <<
         termsubst (x |=> s) (termsubst (x |=> t) a1) =
         termsubst (x |=> termsubst (x |=> s) t) a0 <<
         termsubst (x |=> termsubst (x |=> s) t) a1) /\
    (forall a0 a1.
         termsubst (x |=> s) (termsubst (x |=> t) a0) <<=
         termsubst (x |=> s) (termsubst (x |=> t) a1) =
         termsubst (x |=> termsubst (x |=> s) t) a0 <<=
         termsubst (x |=> termsubst (x |=> s) t) a1) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> !! a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             !! a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> ?? a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             ?? a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) [sufficient4] by MATCH_MP_TAC
      (TAUT `(p /\ q /\ r) /\ s ==> p /\ q /\ r /\ s`), sufficient5;
    formsubst (x |=> s) (formsubst (x |=> t) False) =
    formsubst (x |=> termsubst (x |=> s) t) False /\
    formsubst (x |=> s) (formsubst (x |=> t) True) =
    formsubst (x |=> termsubst (x |=> s) t) True /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 === a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 === a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 << a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 << a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 <<= a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 <<= a1)) /\
    (forall a.
         formsubst (x |=> s) (formsubst (x |=> t) a) =
         formsubst (x |=> termsubst (x |=> s) t) a
         ==> formsubst (x |=> s) (formsubst (x |=> t) (Not a)) =
             formsubst (x |=> termsubst (x |=> s) t) (Not a)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 && a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 && a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 || a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 || a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 --> a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 --> a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 <-> a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 <-> a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> !! a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             !! a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> ?? a0
             (formsubst ((a0 |-> V a0) (x |=> s))
             (formsubst ((a0 |-> V a0) (x |=> t)) a1)) =
             ?? a0
             (formsubst ((a0 |-> V a0) (x |=> termsubst (x |=> s) t)) a1)) [sufficient3] by SIMP_TAC [formsubst], hyp, fact, sufficient4;
    formsubst (x |=> s) (formsubst (x |=> t) False) =
    formsubst (x |=> termsubst (x |=> s) t) False /\
    formsubst (x |=> s) (formsubst (x |=> t) True) =
    formsubst (x |=> termsubst (x |=> s) t) True /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 === a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 === a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 << a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 << a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) (a0 <<= a1)) =
         formsubst (x |=> termsubst (x |=> s) t) (a0 <<= a1)) /\
    (forall a.
         formsubst (x |=> s) (formsubst (x |=> t) a) =
         formsubst (x |=> termsubst (x |=> s) t) a
         ==> formsubst (x |=> s) (formsubst (x |=> t) (Not a)) =
             formsubst (x |=> termsubst (x |=> s) t) (Not a)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 && a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 && a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 || a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 || a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 --> a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 --> a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a0) =
         formsubst (x |=> termsubst (x |=> s) t) a0 /\
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (a0 <-> a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (a0 <-> a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (!! a0 a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (!! a0 a1)) /\
    (forall a0 a1.
         formsubst (x |=> s) (formsubst (x |=> t) a1) =
         formsubst (x |=> termsubst (x |=> s) t) a1
         ==> formsubst (x |=> s) (formsubst (x |=> t) (?? a0 a1)) =
             formsubst (x |=> termsubst (x |=> s) t) (?? a0 a1)) [sufficient2] by ASM_SIMP_TAC [FORMSUBST_SAFE_FOR; SAFE_FOR_ASSIGN; IN_SING; NOT_IN_EMPTY], hyp, fact, sufficient3;
  qed by MATCH_MP_TAC form_INDUCT, sufficient2;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let num_cases_rule = Miz3_inline.prove
 (`!p x. {robinson} |-- formsubst (x |=> Z) p /\
         {robinson} |-- formsubst (x |=> Suc(V x)) p
         ==> {robinson} |-- p`,
  ("@binding:Arithmetic/sigmacomplete.ml:284:4:num_cases_rule:0", {miz|(((!) :(form->bool)->bool)
 (\(p :form).
  (((!) :(num->bool)->bool)
   (\(x :num).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
          (p :form))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((Suc :term->term) ((V :num->term) (x :num))))) (p :form)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool))) (p :form))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
            (p :form))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((Suc :term->term) ((V :num->term) (x :num))))) (p :form)))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool))) (p :form))))))) [2]
  proof
    let x be num;
    let p be form;
    (FINITE:(num->bool)->bool)
    ((x:num) INSERT (VARS:form->num->bool) (p:form)) /\
    (x:num) INSERT (VARS:form->num->bool) (p:form) SUBSET
    (x:num) INSERT (VARS:form->num->bool) (p:form) [3]
      by SIMP_TAC [VARS_FINITE; FINITE_INSERT; SUBSET_REFL];
    ~((VARIANT:(num->bool)->num)
      ((x:num) INSERT (VARS:form->num->bool) (p:form)) IN
      (x:num) INSERT (VARS:form->num->bool) (p:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC NOT_IN_VARIANT),3;
    ~((VARIANT:(num->bool)->num)
      ((x:num) INSERT (VARS:form->num->bool) (p:form)) =
      (x:num)) /\
    ~((VARIANT:(num->bool)->num)
      ((x:num) INSERT (VARS:form->num->bool) (p:form)) IN
      (VARS:form->num->bool) (p:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM IN_INSERT]),4;
    ?(z:num).
        ~((z:num) = (x:num)) /\
        ~((z:num) IN (VARS:form->num->bool) (p:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "VARIANT(x INSERT VARS p)")),5;
    (((!) :(num->bool)->bool)
     (\(z :num).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (z :num))
          ((VARS :form->num->bool) (p :form)))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (z :num)) (x :num))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
              (p :form))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((Suc :term->term) ((V :num->term) (x :num)))))
             (p :form)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (x :num)))) (p :form)))))))) [7]
    proof
      let z be num;
      assume ~((z:num) IN (VARS:form->num->bool) (p:form)) [8];
      assume ~((z:num) = (x:num)) [9];
      !(y:num).
          ~((y:num) IN (FV:form->num->bool) (p:form) /\
            (x:num) IN
            (FVT:term->num->bool)
            (if (y:num) = (x:num)
             then (V:num->term) (z:num)
             else (V:num->term) (y:num))) [10]
      proof
        let y be num;
        (y:num) = (x:num)
        ==> ~((y:num) IN (FV:form->num->bool) (p:form) /\
              (x:num) IN (FVT:term->num->bool) ((V:num->term) (z:num))) [11]
        proof
          assume (y:num) = (x:num) [12];
          ~((x:num) IN (FV:form->num->bool) (p:form) /\
            (x:num) IN {(z:num)}) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),9,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT]),9,12,13;
        ~((y:num) = (x:num))
        ==> ~((y:num) IN (FV:form->num->bool) (p:form) /\
              (x:num) IN (FVT:term->num->bool) ((V:num->term) (y:num))) [14]
        proof
          assume ~((y:num) = (x:num)) [15];
          ~((y:num) IN (FV:form->num->bool) (p:form) /\
            (x:num) IN {(y:num)}) [16]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),9,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT]),9,15,16;
      qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),9,11,14;
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (x :num))
        ((FV :form->num->bool)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num)))) (p :form))))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM; ASSIGN; NOT_EXISTS_THM]),9,10;
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (z :num))
              ((Suc :term->term) ((V :num->term) (x :num)))))
            (p :form))))
         ((((==>) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z :num)) (Z :term)))
             (p :form))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool) (p :form)))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z :num))
               ((V :num->term) (x :num)))) (p :form)))))))) [18]
      proof
        let p be form;
        assume ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (z :num))
                   ((Suc :term->term) ((V :num->term) (x :num)))))
                 (p :form))) [19];
        assume ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (z :num)) (Z :term)))
                 (p :form))) [20];
        assume ~((x:num) IN (FV:form->num->bool) (p:form)) [21];
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((-->) :form->form->form)
           (((?? :num->form->form) (x :num))
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             ((Suc :term->term) ((V :num->term) (x :num))))))
          ((((-->) :form->form->form)
            ((Not :form->form)
             (((?? :num->form->form) (x :num))
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               ((Suc :term->term) ((V :num->term) (x :num)))))))
           (False :form)))) [22]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [imp_swap; axiom_not; iff_imp1; imp_trans]),9,21;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((Not :form->form)
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               (Z :term))))
            (((?? :num->form->form) (x :num))
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              ((Suc :term->term) ((V :num->term) (x :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((-->) :form->form->form)
            ((Not :form->form)
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              (Z :term))))
           ((((-->) :form->form->form)
             ((Not :form->form)
              (((?? :num->form->form) (x :num))
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                ((Suc :term->term) ((V :num->term) (x :num)))))))
            (False :form))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] imp_trans)),9,21,22;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((Not :form->form)
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               (Z :term))))
            (((?? :num->form->form) (x :num))
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              ((Suc :term->term) ((V :num->term) (x :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((||) :form->form->form)
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             (Z :term)))
           (((?? :num->form->form) (x :num))
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             ((Suc :term->term) ((V :num->term) (x :num)))))))) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [canonize_clauses]),9,21,23;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((<->) :form->form->form)
             ((Not :form->form)
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               (Z :term))))
            (((?? :num->form->form) (x :num))
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              ((Suc :term->term) ((V :num->term) (x :num))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((||) :form->form->form)
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             (Z :term)))
           (((?? :num->form->form) (x :num))
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             ((Suc :term->term) ((V :num->term) (x :num)))))))) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP iff_imp1))),9,21,24;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FVT :term->num->bool) ((V :num->term) (z :num))))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((<->) :form->form->form)
              ((Not :form->form)
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                (Z :term))))
             (((?? :num->form->form) (x :num))
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               ((Suc :term->term) ((V :num->term) (x :num)))))))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((||) :form->form->form)
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             (Z :term)))
           (((?? :num->form->form) (x :num))
            ((((===) :term->term->form) ((V :num->term) (z :num)))
             ((Suc :term->term) ((V :num->term) (x :num)))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_SING]),9,21,25;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((||) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (z :num)))
            (Z :term)))
          (((?? :num->form->form) (x :num))
           ((((===) :term->term->form) ((V :num->term) (z :num)))
            ((Suc :term->term) ((V :num->term) (x :num))))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPECL [parse_term "V z"; parse_term "x:num"] num_cases')),9,21,26;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((||) :form->form->form)
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                (Z :term)))
              (((?? :num->form->form) (x :num))
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                ((Suc :term->term) ((V :num->term) (x :num)))))))
            (p :form))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool))) (p :form))) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] modusponens)),9,21,27;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                (Z :term))) (p :form))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form)
              (((?? :num->form->form) (x :num))
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                ((Suc :term->term) ((V :num->term) (x :num))))))
             (p :form)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool))) (p :form))) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ante_disj))),9,21,28;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              (Z :term))) (p :form))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool) (p :form)))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((-->) :form->form->form)
               (((?? :num->form->form) (x :num))
                ((((===) :term->term->form) ((V :num->term) (z :num)))
                 ((Suc :term->term) ((V :num->term) (x :num))))))
              (p :form)))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool))) (p :form)))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP]),9,21,29;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool) (p :form)))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((-->) :form->form->form)
              (((?? :num->form->form) (x :num))
               ((((===) :term->term->form) ((V :num->term) (z :num)))
                ((Suc :term->term) ((V :num->term) (x :num))))))
             (p :form)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool))) (p :form))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!A p x t. A |-- formsubst (x |=> t) p ==> A |-- V x === t --> p\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_ (REPEAT GEN_TAC)\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] modusponens)))\n                     (MATCH_MP_TAC imp_swap))\n                  (GEN_REWRITE_TAC (funpow 3 RAND_CONV) [GSYM FORMSUBST_TRIV]))\n               (CONV_TAC\n                  (funpow 3 RAND_CONV\n                     (SUBS_CONV [SYM (SPEC (parse_term \"x:num\") ASSIGN_TRIV)]))))\n            (TRANS_TAC imp_trans (parse_term \"t === V x\")))\n         (REWRITE_TAC [isubst; eq_sym]))) in\nFIRST_X_ASSUM ((o) MP_TAC (MATCH_MP lemma))"),9,21,20,30;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((!! :num->form->form) (x :num))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) ((V :num->term) (z :num)))
               ((Suc :term->term) ((V :num->term) (x :num)))))
             (p :form)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool))) (p :form))) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] ichoose)))),9,21,20,31;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) ((V :num->term) (z :num)))
              ((Suc :term->term) ((V :num->term) (x :num)))))
            (p :form))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool))) (p :form))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "x:num"))) (MATCH_MP gen))),9,21,20,32;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool))) (p :form)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!A p x t. A |-- formsubst (x |=> t) p ==> A |-- V x === t --> p\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_ (REPEAT GEN_TAC)\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] modusponens)))\n                     (MATCH_MP_TAC imp_swap))\n                  (GEN_REWRITE_TAC (funpow 3 RAND_CONV) [GSYM FORMSUBST_TRIV]))\n               (CONV_TAC\n                  (funpow 3 RAND_CONV\n                     (SUBS_CONV [SYM (SPEC (parse_term \"x:num\") ASSIGN_TRIV)]))))\n            (TRANS_TAC imp_trans (parse_term \"t === V x\")))\n         (REWRITE_TAC [isubst; eq_sym]))) in\nFIRST_X_ASSUM ((o) MP_TAC (MATCH_MP lemma))"),9,21,20,19,33;
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((!! :num->form->form) (z :num)) (p :form))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC gen),9,21,20,19,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC spec),9,21,20,19,35;
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (p :form)))))
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (z :num)) (Z :term)))
               (p :form))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (z :num))
                ((Suc :term->term) ((V :num->term) (x :num)))))
              (p :form)))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (z :num))
              ((V :num->term) (x :num)))) (p :form))))))) [36]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),9,18;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FV :form->num->bool)
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              ((V :num->term) (z :num)))) (p :form))))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (z :num)) (Z :term)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (p :form)))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (z :num))
              ((Suc :term->term) ((V :num->term) (x :num)))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form))))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (z :num))
            ((V :num->term) (x :num))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num)))) (p :form)))))) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "formsubst (x |=> V z) p"), (parse_term "p:form"))),9,36;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (z :num)) (Z :term)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form)))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (z :num))
             ((Suc :term->term) ((V :num->term) (x :num)))))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              ((V :num->term) (z :num)))) (p :form))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (z :num))
           ((V :num->term) (x :num))))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num)))) (p :form))))) [38]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(x IN FV(formsubst (x |=> V z) p))") MP_TAC),9,17,37;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
            (p :form))))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((Suc :term->term) ((V :num->term) (x :num))))) (p :form)))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (x :num)))) (p :form)))) [39]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  (fun th -> ONCE_REWRITE_TAC [GSYM (MATCH_MP FORMSUBST_TWICE th)])),9,8,38;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),9,8,39;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
          (p :form))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((Suc :term->term) ((V :num->term) (x :num))))) (p :form)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      (((formsubst :(num->term)->form->form)
        ((((|=>) :num->term->num->term) (x :num))
         ((V :num->term) (x :num)))) (p :form)))) [40]
      by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "?z. ~(z = x) /\\ ~(z IN VARS p)") STRIP_ASSUME_TAC),6,7;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (Z :term)))
          (p :form))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((Suc :term->term) ((V :num->term) (x :num))))) (p :form)))))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      (((formsubst :(num->term)->form->form) (V :num->term)) (p :form)))) [41]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (RAND_CONV (SUBS_CONV [SYM (SPEC (parse_term "x:num") ASSIGN_TRIV)]))),40;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM FORMSUBST_TRIV]),41;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now full Sigma-1 completeness.                                            *)
(* ------------------------------------------------------------------------- *)

let SIGMAPI1_COMPLETE = Miz3_inline.prove
 (`!v p b. sigmapi b 1 p /\ closed p
           ==> (b /\ holds v p ==> {robinson} |-- p) /\
               (~b /\ ~holds v p ==> {robinson} |-- p --> False)`,
  ("@binding:Arithmetic/sigmacomplete.ml:331:4:SIGMAPI1_COMPLETE:0", {miz|!v p b.
    sigmapi b 1 p /\ closed p
    ==> (b /\ holds v p ==> {robinson} |-- p) /\
        (~b /\ ~holds v p ==> {robinson} |-- p --> False) [1]
proof
  let v be num->num;
  !p b.
      sigmapi b 1 p /\ closed p
      ==> (b /\ holds v p ==> {robinson} |-- p) /\
          (~b /\ ~holds v p ==> {robinson} |-- p --> False) [2]
  proof
    let p be form;
    (!p'.
    complexity p' < complexity p
    ==> (!b.
        sigmapi b 1 p' /\ FV p' = {}
        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
            (~b /\ ~holds v p' ==> {robinson} |-- p' --> False)))
    ==> (!b.
    sigmapi b 1 p /\ FV p = {}
    ==> (b /\ holds v p ==> {robinson} |-- p) /\
       (~b /\ ~holds v p ==> {robinson} |-- p --> False)) [3]
    proof
      assume !p'.
                 complexity p' < complexity p
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)) [4];
      !b. FV False = {} ==> ~b ==> {robinson} |-- False --> False [5]
        from MESON_TAC [imp_refl; truth];
      !b.
          FV False = {}
          ==> (b /\ holds v False ==> {robinson} |-- False) /\
              (~b /\ ~holds v False ==> {robinson} |-- False --> False) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),5;
      (!p'.
           complexity p' < 1
           ==> (!b.
                    sigmapi b 1 p' /\ FV p' = {}
                    ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                        (~b /\ ~holds v p'
                         ==> {robinson} |-- p' --> False)))
      ==> (!b.
               FV False = {}
               ==> (b /\ holds v False ==> {robinson} |-- False) /\
                   (~b /\ ~holds v False
                    ==> {robinson} |-- False --> False)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),6;
      !b. FV True = {} ==> b ==> {robinson} |-- True [8]
        from MESON_TAC [imp_refl; truth];
      !b.
          FV True = {}
          ==> (b /\ holds v True ==> {robinson} |-- True) /\
              (~b /\ ~holds v True ==> {robinson} |-- True --> False) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),8;
      (!p'.
           complexity p' < 1
           ==> (!b.
                    sigmapi b 1 p' /\ FV p' = {}
                    ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                        (~b /\ ~holds v p'
                         ==> {robinson} |-- p' --> False)))
      ==> (!b.
               FV True = {}
               ==> (b /\ holds v True ==> {robinson} |-- True) /\
                   (~b /\ ~holds v True
                    ==> {robinson} |-- True --> False)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),9;
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV False = {}
                ==> (b /\ holds v False ==> {robinson} |-- False) /\
                    (~b /\ ~holds v False
                     ==> {robinson} |-- False --> False))) /\
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV True = {}
                ==> (b /\ holds v True ==> {robinson} |-- True) /\
                    (~b /\ ~holds v True
                     ==> {robinson} |-- True --> False))) [11]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,10;
      !s t.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (s === t) = {}
                   ==> (b /\ holds v (s === t)
                        ==> {robinson} |-- s === t) /\
                       (~b /\ ~holds v (s === t)
                        ==> {robinson} |-- s === t --> False)) [12]
      proof
        let s t be term;
        !b.
            FV (s === t) = {}
            ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
                (~b /\ ~holds v (s === t)
                 ==> {robinson} |-- s === t --> False) [13]
        proof
          let b be bool;
          FVT t = {}
          ==> FVT s = {}
          ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
              (~b /\ ~holds v (s === t)
               ==> {robinson} |-- s === t --> False) [14]
          proof
            assume FVT t = {} [15];
            assume FVT s = {} [16];
            {robinson} |--
            s === t <-> numeral (termval v s) === numeral (termval v t)
            ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
                (~b /\ ~holds v (s === t)
                 ==> {robinson} |-- s === t --> False) [17]
            proof
              assume {robinson} |--
                     s === t <->
                     numeral (termval v s) === numeral (termval v t) [18];
              termval v s = termval v t
              ==> b
              ==> {robinson} |--
                  numeral (termval v s) === numeral (termval v t) [19]
              proof
                assume termval v s = termval v t [20];
                assume b [21];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),16,15,21,20;
              ~(termval v s = termval v t)
              ==> ~b
              ==> {robinson} |--
                  numeral (termval v s) === numeral (termval v t) -->
                  False [22]
              proof
                assume ~(termval v s = termval v t) [23];
                assume ~b [24];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),16,15,24,23;
              (b /\ termval v s = termval v t
               ==> {robinson} |-- s === t) /\
              (~b /\ ~(termval v s = termval v t)
               ==> {robinson} |-- s === t --> False) [25] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (thenl_ (REPEAT STRIP_TAC)
  [FIRST_X_ASSUM
     ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] modusponens)))
        (MATCH_MP iff_imp2));
  FIRST_X_ASSUM
    ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] imp_trans)))
       (MATCH_MP iff_imp1))]),16,15,18,19,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [holds; NOT_LE; NOT_LT]),16,15,18,25;
            {robinson} |-- s === numeral (termval v s) /\
            {robinson} |-- t === numeral (termval v t)
            ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
                (~b /\ ~holds v (s === t)
                 ==> {robinson} |-- s === t --> False) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP cong_eq))),16,15,17;
            (FVT s = {} /\ termval v s = termval v s
             ==> {robinson} |-- s === numeral (termval v s))
            ==> (FVT t = {} /\ termval v t = termval v t
                 ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
                (~b /\ ~holds v (s === t)
                 ==> {robinson} |-- s === t --> False) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP]),16,15,26;
            (FVT t = {} /\ termval v t = termval v t
             ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
                (~b /\ ~holds v (s === t)
                 ==> {robinson} |-- s === t --> False) [28] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "s:term"; parse_term "termval v s"]
     SIGMA1_COMPLETE_TERM)),16,15,27;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "t:term"; parse_term "termval v t"]
     SIGMA1_COMPLETE_TERM)),16,15,28;
          FVT s = {} /\ FVT t = {}
          ==> (b /\ holds v (s === t) ==> {robinson} |-- s === t) /\
              (~b /\ ~holds v (s === t)
               ==> {robinson} |-- s === t --> False) [29]
            by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),14;
        qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; EMPTY_UNION]),29;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),13;
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (a0 === a1) = {}
                   ==> (b /\ holds v (a0 === a1)
                        ==> {robinson} |-- a0 === a1) /\
                       (~b /\ ~holds v (a0 === a1)
                        ==> {robinson} |-- a0 === a1 --> False)) [30]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "t:term"]),12;
      !s t.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (s << t) = {}
                   ==> (b /\ holds v (s << t)
                        ==> {robinson} |-- s << t) /\
                       (~b /\ ~holds v (s << t)
                        ==> {robinson} |-- s << t --> False)) [31]
      proof
        let s t be term;
        !b.
            FV (s << t) = {}
            ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
                (~b /\ ~holds v (s << t)
                 ==> {robinson} |-- s << t --> False) [32]
        proof
          let b be bool;
          FVT t = {}
          ==> FVT s = {}
          ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
              (~b /\ ~holds v (s << t)
               ==> {robinson} |-- s << t --> False) [33]
          proof
            assume FVT t = {} [34];
            assume FVT s = {} [35];
            {robinson} |--
            s << t <-> numeral (termval v s) << numeral (termval v t)
            ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
                (~b /\ ~holds v (s << t)
                 ==> {robinson} |-- s << t --> False) [36]
            proof
              assume {robinson} |--
                     s << t <->
                     numeral (termval v s) << numeral (termval v t) [37];
              termval v s < termval v t
              ==> b
              ==> {robinson} |--
                  numeral (termval v s) << numeral (termval v t) [38]
              proof
                assume termval v s < termval v t [39];
                assume b [40];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),35,34,40,39;
              termval v t <= termval v s
              ==> ~b
              ==> {robinson} |--
                  numeral (termval v s) << numeral (termval v t) -->
                  False [41]
              proof
                assume termval v t <= termval v s [42];
                assume ~b [43];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),35,34,43,42;
              (b /\ termval v s < termval v t
               ==> {robinson} |-- s << t) /\
              (~b /\ termval v t <= termval v s
               ==> {robinson} |-- s << t --> False) [44] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (thenl_ (REPEAT STRIP_TAC)
  [FIRST_X_ASSUM
     ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] modusponens)))
        (MATCH_MP iff_imp2));
  FIRST_X_ASSUM
    ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] imp_trans)))
       (MATCH_MP iff_imp1))]),35,34,37,38,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [holds; NOT_LE; NOT_LT]),35,34,37,44;
            {robinson} |-- s === numeral (termval v s) /\
            {robinson} |-- t === numeral (termval v t)
            ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
                (~b /\ ~holds v (s << t)
                 ==> {robinson} |-- s << t --> False) [45]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP cong_lt))),35,34,36;
            (FVT s = {} /\ termval v s = termval v s
             ==> {robinson} |-- s === numeral (termval v s))
            ==> (FVT t = {} /\ termval v t = termval v t
                 ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
                (~b /\ ~holds v (s << t)
                 ==> {robinson} |-- s << t --> False) [46]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP]),35,34,45;
            (FVT t = {} /\ termval v t = termval v t
             ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
                (~b /\ ~holds v (s << t)
                 ==> {robinson} |-- s << t --> False) [47] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "s:term"; parse_term "termval v s"]
     SIGMA1_COMPLETE_TERM)),35,34,46;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "t:term"; parse_term "termval v t"]
     SIGMA1_COMPLETE_TERM)),35,34,47;
          FVT s = {} /\ FVT t = {}
          ==> (b /\ holds v (s << t) ==> {robinson} |-- s << t) /\
              (~b /\ ~holds v (s << t)
               ==> {robinson} |-- s << t --> False) [48]
            by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),33;
        qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; EMPTY_UNION]),48;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),32;
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (a0 << a1) = {}
                   ==> (b /\ holds v (a0 << a1)
                        ==> {robinson} |-- a0 << a1) /\
                       (~b /\ ~holds v (a0 << a1)
                        ==> {robinson} |-- a0 << a1 --> False)) [49]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "t:term"]),31;
      !s t.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (s <<= t) = {}
                   ==> (b /\ holds v (s <<= t)
                        ==> {robinson} |-- s <<= t) /\
                       (~b /\ ~holds v (s <<= t)
                        ==> {robinson} |-- s <<= t --> False)) [50]
      proof
        let s t be term;
        !b.
            FV (s <<= t) = {}
            ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
                (~b /\ ~holds v (s <<= t)
                 ==> {robinson} |-- s <<= t --> False) [51]
        proof
          let b be bool;
          FVT t = {}
          ==> FVT s = {}
          ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
              (~b /\ ~holds v (s <<= t)
               ==> {robinson} |-- s <<= t --> False) [52]
          proof
            assume FVT t = {} [53];
            assume FVT s = {} [54];
            {robinson} |--
            s <<= t <-> numeral (termval v s) <<= numeral (termval v t)
            ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
                (~b /\ ~holds v (s <<= t)
                 ==> {robinson} |-- s <<= t --> False) [55]
            proof
              assume {robinson} |--
                     s <<= t <->
                     numeral (termval v s) <<= numeral (termval v t) [56];
              termval v s <= termval v t
              ==> b
              ==> {robinson} |--
                  numeral (termval v s) <<= numeral (termval v t) [57]
              proof
                assume termval v s <= termval v t [58];
                assume b [59];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),54,53,59,58;
              termval v t < termval v s
              ==> ~b
              ==> {robinson} |--
                  numeral (termval v s) <<= numeral (termval v t) -->
                  False [60]
              proof
                assume termval v t < termval v s [61];
                assume ~b [62];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ATOM_EQ_FALSE;
  ATOM_EQ_TRUE;
  ATOM_LT_FALSE;
  ATOM_LT_TRUE;
  ATOM_LE_FALSE;
  ATOM_LE_TRUE]),54,53,62,61;
              (b /\ termval v s <= termval v t
               ==> {robinson} |-- s <<= t) /\
              (~b /\ termval v t < termval v s
               ==> {robinson} |-- s <<= t --> False) [63] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (thenl_ (REPEAT STRIP_TAC)
  [FIRST_X_ASSUM
     ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] modusponens)))
        (MATCH_MP iff_imp2));
  FIRST_X_ASSUM
    ((o) ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] imp_trans)))
       (MATCH_MP iff_imp1))]),54,53,56,57,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [holds; NOT_LE; NOT_LT]),54,53,56,63;
            {robinson} |-- s === numeral (termval v s) /\
            {robinson} |-- t === numeral (termval v t)
            ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
                (~b /\ ~holds v (s <<= t)
                 ==> {robinson} |-- s <<= t --> False) [64]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP cong_le))),54,53,55;
            (FVT s = {} /\ termval v s = termval v s
             ==> {robinson} |-- s === numeral (termval v s))
            ==> (FVT t = {} /\ termval v t = termval v t
                 ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
                (~b /\ ~holds v (s <<= t)
                 ==> {robinson} |-- s <<= t --> False) [65]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP]),54,53,64;
            (FVT t = {} /\ termval v t = termval v t
             ==> {robinson} |-- t === numeral (termval v t))
            ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
                (~b /\ ~holds v (s <<= t)
                 ==> {robinson} |-- s <<= t --> False) [66] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "s:term"; parse_term "termval v s"]
     SIGMA1_COMPLETE_TERM)),54,53,65;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "v:num->num"; parse_term "t:term"; parse_term "termval v t"]
     SIGMA1_COMPLETE_TERM)),54,53,66;
          FVT s = {} /\ FVT t = {}
          ==> (b /\ holds v (s <<= t) ==> {robinson} |-- s <<= t) /\
              (~b /\ ~holds v (s <<= t)
               ==> {robinson} |-- s <<= t --> False) [67]
            by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),52;
        qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; EMPTY_UNION]),67;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),51;
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   FV (a0 <<= a1) = {}
                   ==> (b /\ holds v (a0 <<= a1)
                        ==> {robinson} |-- a0 <<= a1) /\
                       (~b /\ ~holds v (a0 <<= a1)
                        ==> {robinson} |-- a0 <<= a1 --> False)) [68]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "t:term"]),50;
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 === a1) = {}
                    ==> (b /\ holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1) /\
                        (~b /\ ~holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 << a1) = {}
                    ==> (b /\ holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1) /\
                        (~b /\ ~holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 <<= a1) = {}
                    ==> (b /\ holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1) /\
                        (~b /\ ~holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1 --> False))) [69]
        by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),30,49,68;
      !p.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False)))
          ==> (!p'.
                   complexity p' < complexity p + 3
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   sigmapi (~b) 1 p /\ FV (Not p) = {}
                   ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                       (~b /\ ~holds v (Not p)
                        ==> {robinson} |-- Not p --> False)) [70]
      proof
        let p be form;
        complexity p < complexity p + 3 [71] from ARITH_TAC;
        (!b.
             sigmapi b 1 p /\ FV p = {}
             ==> (b /\ holds v p ==> {robinson} |-- p) /\
                 (~b /\ ~holds v p ==> {robinson} |-- p --> False))
        ==> (!b.
                 sigmapi (~b) 1 p /\ FV (Not p) = {}
                 ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                     (~b /\ ~holds v (Not p)
                      ==> {robinson} |-- Not p --> False)) [72]
        proof
          assume !b.
                     sigmapi b 1 p /\ FV p = {}
                     ==> (b /\ holds v p ==> {robinson} |-- p) /\
                         (~b /\ ~holds v p
                          ==> {robinson} |-- p --> False) [73];
          !b.
              sigmapi (~b) 1 p /\ FV (Not p) = {}
              ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                  (~b /\ ~holds v (Not p)
                   ==> {robinson} |-- Not p --> False) [74]
          proof
            let b be bool;
            FV p = {}
            ==> sigmapi (~b) 1 p
            ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                (~b /\ ~holds v (Not p)
                 ==> {robinson} |-- Not p --> False) [75]
            proof
              assume FV p = {} [76];
              assume sigmapi (~b) 1 p [77];
              (~T /\ holds v p ==> {robinson} |-- p) /\
              (T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (T /\ ~holds v p ==> {robinson} |-- Not p) /\
                  (~T /\ holds v p ==> {robinson} |-- Not p --> False) [78]
                by MIZ3_HOL_CONTEXT [""; ""] (CANONIZE_TAC),77,76;
              (~F /\ holds v p ==> {robinson} |-- p) /\
              (F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (F /\ ~holds v p ==> {robinson} |-- Not p) /\
                  (~F /\ holds v p ==> {robinson} |-- Not p --> False) [79]
                by MIZ3_HOL_CONTEXT [""; ""] (CANONIZE_TAC),77,76;
              (~b /\ holds v p ==> {robinson} |-- p) /\
              (b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (b /\ ~holds v p ==> {robinson} |-- Not p) /\
                  (~b /\ holds v p ==> {robinson} |-- Not p --> False) [80]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),77,76,78,79;
              (sigmapi (~b) 1 p /\ FV p = {}
               ==> (~b /\ holds v p ==> {robinson} |-- p) /\
                   (~ ~b /\ ~holds v p ==> {robinson} |-- p --> False))
              ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                  (~b /\ ~holds v (Not p)
                   ==> {robinson} |-- Not p --> False) [81]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [holds]),77,76,80;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "~b")))),73,77,76,81;
            sigmapi (~b) 1 p /\ FV p = {}
            ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                (~b /\ ~holds v (Not p)
                 ==> {robinson} |-- Not p --> False) [82]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),73,75;
          qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV]),73,82;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),73,74;
        (complexity p < complexity p + 3
         ==> (!b.
                  sigmapi b 1 p /\ FV p = {}
                  ==> (b /\ holds v p ==> {robinson} |-- p) /\
                      (~b /\ ~holds v p ==> {robinson} |-- p --> False)))
        ==> (!b.
                 sigmapi (~b) 1 p /\ FV (Not p) = {}
                 ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                     (~b /\ ~holds v (Not p)
                      ==> {robinson} |-- Not p --> False)) [83]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),71,72;
        (!p'.
             complexity p' < complexity p + 3
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 sigmapi (~b) 1 p /\ FV (Not p) = {}
                 ==> (b /\ holds v (Not p) ==> {robinson} |-- Not p) /\
                     (~b /\ ~holds v (Not p)
                      ==> {robinson} |-- Not p --> False)) [84]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:form")))),83;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),84;
      !a.
          ((!p'.
                complexity p' < complexity a
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a /\ FV a = {}
                    ==> (b /\ holds v a ==> {robinson} |-- a) /\
                        (~b /\ ~holds v a
                         ==> {robinson} |-- a --> False)))
          ==> (!p'.
                   complexity p' < complexity a + 3
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   sigmapi (~b) 1 a /\ FV (Not a) = {}
                   ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                       (~b /\ ~holds v (Not a)
                        ==> {robinson} |-- Not a --> False)) [85]
        by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:form")),70;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False))) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 q /\ FV q = {}
                    ==> (b /\ holds v q ==> {robinson} |-- q) /\
                        (~b /\ ~holds v q
                         ==> {robinson} |-- q --> False)))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 6
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p && q) = {}
                   ==> (b /\ holds v (p && q)
                        ==> {robinson} |-- p && q) /\
                       (~b /\ ~holds v (p && q)
                        ==> {robinson} |-- p && q --> False)) [86]
      proof
        let p q be form;
        (!p'.
             complexity p' < complexity p + complexity q + 6
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p && q) = {}
                 ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                     (~b /\ ~holds v (p && q)
                      ==> {robinson} |-- p && q --> False)) [87]
        proof
          assume !p'.
                     complexity p' < complexity p + complexity q + 6
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [88];
          !b.
              (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p && q) = {}
              ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                  (~b /\ ~holds v (p && q)
                   ==> {robinson} |-- p && q --> False) [89]
          proof
            let b be bool;
            FV q = {}
            ==> FV p = {}
            ==> sigmapi b 1 q
            ==> sigmapi b 1 p
            ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                (~b /\ ~holds v (p && q)
                 ==> {robinson} |-- p && q --> False) [90]
            proof
              assume FV q = {} [91];
              assume FV p = {} [92];
              assume sigmapi b 1 q [93];
              assume sigmapi b 1 p [94];
              holds v q
              ==> holds v p
              ==> (holds v p ==> {robinson} |-- p)
              ==> (holds v q ==> {robinson} |-- q)
              ==> {robinson} |-- (p --> q --> False) --> False [95]
              proof
                assume holds v q [96];
                assume holds v p [97];
                assume holds v p ==> {robinson} |-- p [98];
                assume holds v q ==> {robinson} |-- q [99];
                {robinson} |-- p [100]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),94,93,92,91,99,98,97,96;
                {robinson} |-- q [101]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),94,93,92,91,99,98,97,96;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CANONIZE_TAC),94,93,92,91,99,98,97,96,100,101;
              (holds v q ==> {robinson} |-- q)
              ==> (holds v p ==> {robinson} |-- p)
              ==> holds v p /\ holds v q
              ==> {robinson} |-- (p --> q --> False) --> False [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),94,93,92,91,95;
              (T /\ holds v q ==> {robinson} |-- q) /\
              (~T /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (T /\ holds v p ==> {robinson} |-- p) /\
                  (~T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (T /\ holds v p /\ holds v q
                   ==> {robinson} |-- (p --> q --> False) --> False) /\
                  (~T /\ ~(holds v p /\ holds v q)
                   ==> {robinson} |-- p --> q --> False) [103]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),94,93,92,91,102;
              ~(holds v p /\ holds v q)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> {robinson} |-- p --> q --> False [104]
              proof
                assume ~(holds v p /\ holds v q) [105];
                assume ~holds v p ==> {robinson} |-- p --> False [106];
                assume ~holds v q ==> {robinson} |-- q --> False [107];
                {robinson} |-- p --> False \/
                {robinson} |-- q --> False [108]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),94,93,92,91,107,106,105;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CANONIZE_TAC),94,93,92,91,107,106,105,108;
              (~holds v q ==> {robinson} |-- q --> False)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> ~(holds v p /\ holds v q)
              ==> {robinson} |-- p --> q --> False [109]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),94,93,92,91,104;
              (F /\ holds v q ==> {robinson} |-- q) /\
              (~F /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (F /\ holds v p ==> {robinson} |-- p) /\
                  (~F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (F /\ holds v p /\ holds v q
                   ==> {robinson} |-- (p --> q --> False) --> False) /\
                  (~F /\ ~(holds v p /\ holds v q)
                   ==> {robinson} |-- p --> q --> False) [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),94,93,92,91,109;
              (b /\ holds v q ==> {robinson} |-- q) /\
              (~b /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (b /\ holds v p ==> {robinson} |-- p) /\
                  (~b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (b /\ holds v p /\ holds v q
                   ==> {robinson} |-- (p --> q --> False) --> False) /\
                  (~b /\ ~(holds v p /\ holds v q)
                   ==> {robinson} |-- p --> q --> False) [111]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),94,93,92,91,103,110;
              (sigmapi b 1 q
               ==> (b /\ holds v q ==> {robinson} |-- q) /\
                   (~b /\ ~holds v q ==> {robinson} |-- q --> False))
              ==> (sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False))
              ==> (b /\ holds v p /\ holds v q
                   ==> {robinson} |-- (p --> q --> False) --> False) /\
                  (~b /\ ~(holds v p /\ holds v q)
                   ==> {robinson} |-- p --> q --> False) [112]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),94,93,92,91,111;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v p /\ holds v q
                   ==> {robinson} |-- (p --> q --> False) --> False) /\
                  (~b /\ ~(holds v p /\ holds v q)
                   ==> {robinson} |-- p --> q --> False) [113]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (SPEC (parse_term "b:bool"))))),94,93,92,91,112;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                  (~b /\ ~holds v (p && q)
                   ==> {robinson} |-- p && q --> False) [114]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [holds; canonize_clauses]),94,93,92,91,113;
              (complexity p < complexity p + complexity q + 6
               ==> (!b.
                        sigmapi b 1 p /\ FV p = {}
                        ==> (b /\ holds v p ==> {robinson} |-- p) /\
                            (~b /\ ~holds v p
                             ==> {robinson} |-- p --> False)))
              ==> (!b.
                       sigmapi b 1 q /\ FV q = {}
                       ==> (b /\ holds v q ==> {robinson} |-- q) /\
                           (~b /\ ~holds v q
                            ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                  (~b /\ ~holds v (p && q)
                   ==> {robinson} |-- p && q --> False) [115]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ASM_REWRITE_TAC [IMP_IMP]]),94,93,92,91,114;
              (!b.
                   sigmapi b 1 q /\ FV q = {}
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (complexity p < complexity p + complexity q + 6
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                  (~b /\ ~holds v (p && q)
                   ==> {robinson} |-- p && q --> False) [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q ==> r <=> q ==> p ==> r")]),94,93,92,91,115;
              (complexity q < complexity p + complexity q + 6
               ==> (!b.
                        sigmapi b 1 q /\ FV q = {}
                        ==> (b /\ holds v q ==> {robinson} |-- q) /\
                            (~b /\ ~holds v q
                             ==> {robinson} |-- q --> False)))
              ==> (complexity p < complexity p + complexity q + 6
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                  (~b /\ ~holds v (p && q)
                   ==> {robinson} |-- p && q --> False) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ALL_TAC]),94,93,92,91,116;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:form") th))
       (MP_TAC (SPEC (parse_term "q:form") th)))),88,94,93,92,91,117;
            (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV p = {} /\ FV q = {}
            ==> (b /\ holds v (p && q) ==> {robinson} |-- p && q) /\
                (~b /\ ~holds v (p && q)
                 ==> {robinson} |-- p && q --> False) [118]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),88,90;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV; EMPTY_UNION]),88,118;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),88,89;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),87;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a0 /\ FV a0 = {}
                    ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                        (~b /\ ~holds v a0
                         ==> {robinson} |-- a0 --> False))) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 6
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                   FV (a0 && a1) = {}
                   ==> (b /\ holds v (a0 && a1)
                        ==> {robinson} |-- a0 && a1) /\
                       (~b /\ ~holds v (a0 && a1)
                        ==> {robinson} |-- a0 && a1 --> False)) [119]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),86;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False))) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 q /\ FV q = {}
                    ==> (b /\ holds v q ==> {robinson} |-- q) /\
                        (~b /\ ~holds v q
                         ==> {robinson} |-- q --> False)))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 16
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p || q) = {}
                   ==> (b /\ holds v (p || q)
                        ==> {robinson} |-- p || q) /\
                       (~b /\ ~holds v (p || q)
                        ==> {robinson} |-- p || q --> False)) [120]
      proof
        let p q be form;
        (!p'.
             complexity p' < complexity p + complexity q + 16
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p || q) = {}
                 ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                     (~b /\ ~holds v (p || q)
                      ==> {robinson} |-- p || q --> False)) [121]
        proof
          assume !p'.
                     complexity p' < complexity p + complexity q + 16
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [122];
          !b.
              (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV (p || q) = {}
              ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                  (~b /\ ~holds v (p || q)
                   ==> {robinson} |-- p || q --> False) [123]
          proof
            let b be bool;
            FV q = {}
            ==> FV p = {}
            ==> sigmapi b 1 q
            ==> sigmapi b 1 p
            ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                (~b /\ ~holds v (p || q)
                 ==> {robinson} |-- p || q --> False) [124]
            proof
              assume FV q = {} [125];
              assume FV p = {} [126];
              assume sigmapi b 1 q [127];
              assume sigmapi b 1 p [128];
              holds v p
              ==> (holds v p ==> {robinson} |-- p)
              ==> (holds v q ==> {robinson} |-- q)
              ==> {robinson} |-- Not p --> Not q --> False [129]
              proof
                assume holds v p [130];
                assume holds v p ==> {robinson} |-- p [131];
                assume holds v q ==> {robinson} |-- q [132];
                {robinson} |-- p \/ {robinson} |-- q [133]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),128,127,126,125,132,131,130;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CANONIZE_TAC),128,127,126,125,132,131,130,133;
              holds v q
              ==> (holds v p ==> {robinson} |-- p)
              ==> (holds v q ==> {robinson} |-- q)
              ==> {robinson} |-- Not p --> Not q --> False [134]
              proof
                assume holds v q [135];
                assume holds v p ==> {robinson} |-- p [136];
                assume holds v q ==> {robinson} |-- q [137];
                {robinson} |-- p \/ {robinson} |-- q [138]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),128,127,126,125,137,136,135;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CANONIZE_TAC),128,127,126,125,137,136,135,138;
              (holds v q ==> {robinson} |-- q)
              ==> (holds v p ==> {robinson} |-- p)
              ==> holds v p \/ holds v q
              ==> {robinson} |-- Not p --> Not q --> False [139]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),128,127,126,125,129,134;
              (T /\ holds v q ==> {robinson} |-- q) /\
              (~T /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (T /\ holds v p ==> {robinson} |-- p) /\
                  (~T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (T /\ (holds v p \/ holds v q)
                   ==> {robinson} |-- Not p --> Not q --> False) /\
                  (~T /\ ~(holds v p \/ holds v q)
                   ==> {robinson} |--
                       (Not p --> Not q --> False) --> False) [140]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),128,127,126,125,139;
              ~(holds v p \/ holds v q)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> {robinson} |-- (Not p --> Not q --> False) --> False [141]
              proof
                assume ~(holds v p \/ holds v q) [142];
                assume ~holds v p ==> {robinson} |-- p --> False [143];
                assume ~holds v q ==> {robinson} |-- q --> False [144];
                {robinson} |-- p --> False \/ {robinson} |-- False [145]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),128,127,126,125,144,143,142;
                {robinson} |-- q --> False \/ {robinson} |-- False [146]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),128,127,126,125,144,143,142;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CANONIZE_TAC),128,127,126,125,144,143,142,145,146;
              (~holds v q ==> {robinson} |-- q --> False)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> ~(holds v p \/ holds v q)
              ==> {robinson} |-- (Not p --> Not q --> False) --> False [147]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),128,127,126,125,141;
              (F /\ holds v q ==> {robinson} |-- q) /\
              (~F /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (F /\ holds v p ==> {robinson} |-- p) /\
                  (~F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (F /\ (holds v p \/ holds v q)
                   ==> {robinson} |-- Not p --> Not q --> False) /\
                  (~F /\ ~(holds v p \/ holds v q)
                   ==> {robinson} |--
                       (Not p --> Not q --> False) --> False) [148]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),128,127,126,125,147;
              (b /\ holds v q ==> {robinson} |-- q) /\
              (~b /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (b /\ holds v p ==> {robinson} |-- p) /\
                  (~b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (b /\ (holds v p \/ holds v q)
                   ==> {robinson} |-- Not p --> Not q --> False) /\
                  (~b /\ ~(holds v p \/ holds v q)
                   ==> {robinson} |--
                       (Not p --> Not q --> False) --> False) [149]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),128,127,126,125,140,148;
              (sigmapi b 1 q
               ==> (b /\ holds v q ==> {robinson} |-- q) /\
                   (~b /\ ~holds v q ==> {robinson} |-- q --> False))
              ==> (sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False))
              ==> (b /\ (holds v p \/ holds v q)
                   ==> {robinson} |-- Not p --> Not q --> False) /\
                  (~b /\ ~(holds v p \/ holds v q)
                   ==> {robinson} |--
                       (Not p --> Not q --> False) --> False) [150]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),128,127,126,125,149;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ (holds v p \/ holds v q)
                   ==> {robinson} |-- Not p --> Not q --> False) /\
                  (~b /\ ~(holds v p \/ holds v q)
                   ==> {robinson} |--
                       (Not p --> Not q --> False) --> False) [151]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (SPEC (parse_term "b:bool"))))),128,127,126,125,150;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                  (~b /\ ~holds v (p || q)
                   ==> {robinson} |-- p || q --> False) [152]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [holds; canonize_clauses]),128,127,126,125,151;
              (complexity p < complexity p + complexity q + 16
               ==> (!b.
                        sigmapi b 1 p /\ FV p = {}
                        ==> (b /\ holds v p ==> {robinson} |-- p) /\
                            (~b /\ ~holds v p
                             ==> {robinson} |-- p --> False)))
              ==> (!b.
                       sigmapi b 1 q /\ FV q = {}
                       ==> (b /\ holds v q ==> {robinson} |-- q) /\
                           (~b /\ ~holds v q
                            ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                  (~b /\ ~holds v (p || q)
                   ==> {robinson} |-- p || q --> False) [153]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ASM_REWRITE_TAC [IMP_IMP]]),128,127,126,125,152;
              (!b.
                   sigmapi b 1 q /\ FV q = {}
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (complexity p < complexity p + complexity q + 16
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                  (~b /\ ~holds v (p || q)
                   ==> {robinson} |-- p || q --> False) [154]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q ==> r <=> q ==> p ==> r")]),128,127,126,125,153;
              (complexity q < complexity p + complexity q + 16
               ==> (!b.
                        sigmapi b 1 q /\ FV q = {}
                        ==> (b /\ holds v q ==> {robinson} |-- q) /\
                            (~b /\ ~holds v q
                             ==> {robinson} |-- q --> False)))
              ==> (complexity p < complexity p + complexity q + 16
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                  (~b /\ ~holds v (p || q)
                   ==> {robinson} |-- p || q --> False) [155]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ALL_TAC]),128,127,126,125,154;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:form") th))
       (MP_TAC (SPEC (parse_term "q:form") th)))),122,128,127,126,125,155;
            (sigmapi b 1 p /\ sigmapi b 1 q) /\ FV p = {} /\ FV q = {}
            ==> (b /\ holds v (p || q) ==> {robinson} |-- p || q) /\
                (~b /\ ~holds v (p || q)
                 ==> {robinson} |-- p || q --> False) [156]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),122,124;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV; EMPTY_UNION]),122,156;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),122,123;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),121;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a0 /\ FV a0 = {}
                    ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                        (~b /\ ~holds v a0
                         ==> {robinson} |-- a0 --> False))) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 16
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                   FV (a0 || a1) = {}
                   ==> (b /\ holds v (a0 || a1)
                        ==> {robinson} |-- a0 || a1) /\
                       (~b /\ ~holds v (a0 || a1)
                        ==> {robinson} |-- a0 || a1 --> False)) [157]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),120;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False))) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 q /\ FV q = {}
                    ==> (b /\ holds v q ==> {robinson} |-- q) /\
                        (~b /\ ~holds v q
                         ==> {robinson} |-- q --> False)))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 1
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi (~b) 1 p /\ sigmapi b 1 q) /\
                   FV (p --> q) = {}
                   ==> (b /\ holds v (p --> q)
                        ==> {robinson} |-- p --> q) /\
                       (~b /\ ~holds v (p --> q)
                        ==> {robinson} |-- (p --> q) --> False)) [158]
      proof
        let p q be form;
        (!p'.
             complexity p' < complexity p + complexity q + 1
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 (sigmapi (~b) 1 p /\ sigmapi b 1 q) /\
                 FV (p --> q) = {}
                 ==> (b /\ holds v (p --> q)
                      ==> {robinson} |-- p --> q) /\
                     (~b /\ ~holds v (p --> q)
                      ==> {robinson} |-- (p --> q) --> False)) [159]
        proof
          assume !p'.
                     complexity p' < complexity p + complexity q + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [160];
          !b.
              (sigmapi (~b) 1 p /\ sigmapi b 1 q) /\ FV (p --> q) = {}
              ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                  (~b /\ ~holds v (p --> q)
                   ==> {robinson} |-- (p --> q) --> False) [161]
          proof
            let b be bool;
            FV q = {}
            ==> FV p = {}
            ==> sigmapi b 1 q
            ==> sigmapi (~b) 1 p
            ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                (~b /\ ~holds v (p --> q)
                 ==> {robinson} |-- (p --> q) --> False) [162]
            proof
              assume FV q = {} [163];
              assume FV p = {} [164];
              assume sigmapi b 1 q [165];
              assume sigmapi (~b) 1 p [166];
              (holds v p ==> holds v q)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (holds v q ==> {robinson} |-- q)
              ==> {robinson} |-- p --> q [167]
              proof
                assume holds v p ==> holds v q [168];
                assume ~holds v p ==> {robinson} |-- p --> False [169];
                assume holds v q ==> {robinson} |-- q [170];
                {robinson} |-- p --> False \/ {robinson} |-- q [171]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),166,165,164,163,170,169,168;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CANONIZE_TAC),166,165,164,163,170,169,168,171;
              (holds v q ==> {robinson} |-- q)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (holds v p ==> holds v q)
              ==> {robinson} |-- p --> q [172]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),166,165,164,163,167;
              (T /\ holds v q ==> {robinson} |-- q) /\
              (~T /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~T /\ holds v p ==> {robinson} |-- p) /\
                  (T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (T /\ (holds v p ==> holds v q)
                   ==> {robinson} |-- p --> q) /\
                  (~T /\ ~(holds v p ==> holds v q)
                   ==> {robinson} |-- (p --> q) --> False) [173]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),166,165,164,163,172;
              ~(holds v p ==> holds v q)
              ==> (holds v p ==> {robinson} |-- p)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> {robinson} |-- (p --> q) --> False [174]
              proof
                assume ~(holds v p ==> holds v q) [175];
                assume holds v p ==> {robinson} |-- p [176];
                assume ~holds v q ==> {robinson} |-- q --> False [177];
                {robinson} |-- p [178]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),166,165,164,163,177,176,175;
                {robinson} |-- q --> False \/ {robinson} |-- False [179]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),166,165,164,163,177,176,175;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CANONIZE_TAC),166,165,164,163,177,176,175,178,179;
              (~holds v q ==> {robinson} |-- q --> False)
              ==> (holds v p ==> {robinson} |-- p)
              ==> ~(holds v p ==> holds v q)
              ==> {robinson} |-- (p --> q) --> False [180]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),166,165,164,163,174;
              (F /\ holds v q ==> {robinson} |-- q) /\
              (~F /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~F /\ holds v p ==> {robinson} |-- p) /\
                  (F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (F /\ (holds v p ==> holds v q)
                   ==> {robinson} |-- p --> q) /\
                  (~F /\ ~(holds v p ==> holds v q)
                   ==> {robinson} |-- (p --> q) --> False) [181]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),166,165,164,163,180;
              (b /\ holds v q ==> {robinson} |-- q) /\
              (~b /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~b /\ holds v p ==> {robinson} |-- p) /\
                  (b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (b /\ (holds v p ==> holds v q)
                   ==> {robinson} |-- p --> q) /\
                  (~b /\ ~(holds v p ==> holds v q)
                   ==> {robinson} |-- (p --> q) --> False) [182]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),166,165,164,163,173,181;
              (sigmapi b 1 q
               ==> (b /\ holds v q ==> {robinson} |-- q) /\
                   (~b /\ ~holds v q ==> {robinson} |-- q --> False))
              ==> (sigmapi (~b) 1 p
                   ==> (~b /\ holds v p ==> {robinson} |-- p) /\
                       (~ ~b /\ ~holds v p
                        ==> {robinson} |-- p --> False))
              ==> (b /\ (holds v p ==> holds v q)
                   ==> {robinson} |-- p --> q) /\
                  (~b /\ ~(holds v p ==> holds v q)
                   ==> {robinson} |-- (p --> q) --> False) [183]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),166,165,164,163,182;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ (holds v p ==> holds v q)
                   ==> {robinson} |-- p --> q) /\
                  (~b /\ ~(holds v p ==> holds v q)
                   ==> {robinson} |-- (p --> q) --> False) [184] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ((o) MP_TAC (SPEC (parse_term "~b")))
     ((o) MP_TAC (SPEC (parse_term "b:bool"))))),166,165,164,163,183;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                  (~b /\ ~holds v (p --> q)
                   ==> {robinson} |-- (p --> q) --> False) [185]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [holds; canonize_clauses]),166,165,164,163,184;
              (complexity p < complexity p + complexity q + 1
               ==> (!b.
                        sigmapi b 1 p /\ FV p = {}
                        ==> (b /\ holds v p ==> {robinson} |-- p) /\
                            (~b /\ ~holds v p
                             ==> {robinson} |-- p --> False)))
              ==> (!b.
                       sigmapi b 1 q /\ FV q = {}
                       ==> (b /\ holds v q ==> {robinson} |-- q) /\
                           (~b /\ ~holds v q
                            ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                  (~b /\ ~holds v (p --> q)
                   ==> {robinson} |-- (p --> q) --> False) [186]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ASM_REWRITE_TAC [IMP_IMP]]),166,165,164,163,185;
              (!b.
                   sigmapi b 1 q /\ FV q = {}
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (complexity p < complexity p + complexity q + 1
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                  (~b /\ ~holds v (p --> q)
                   ==> {robinson} |-- (p --> q) --> False) [187]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q ==> r <=> q ==> p ==> r")]),166,165,164,163,186;
              (complexity q < complexity p + complexity q + 1
               ==> (!b.
                        sigmapi b 1 q /\ FV q = {}
                        ==> (b /\ holds v q ==> {robinson} |-- q) /\
                            (~b /\ ~holds v q
                             ==> {robinson} |-- q --> False)))
              ==> (complexity p < complexity p + complexity q + 1
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                  (~b /\ ~holds v (p --> q)
                   ==> {robinson} |-- (p --> q) --> False) [188]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ALL_TAC]),166,165,164,163,187;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:form") th))
       (MP_TAC (SPEC (parse_term "q:form") th)))),160,166,165,164,163,188;
            (sigmapi (~b) 1 p /\ sigmapi b 1 q) /\
            FV p = {} /\
            FV q = {}
            ==> (b /\ holds v (p --> q) ==> {robinson} |-- p --> q) /\
                (~b /\ ~holds v (p --> q)
                 ==> {robinson} |-- (p --> q) --> False) [189]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),160,162;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV; EMPTY_UNION]),160,189;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),160,161;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),159;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a0 /\ FV a0 = {}
                    ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                        (~b /\ ~holds v a0
                         ==> {robinson} |-- a0 --> False))) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 1
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                   FV (a0 --> a1) = {}
                   ==> (b /\ holds v (a0 --> a1)
                        ==> {robinson} |-- a0 --> a1) /\
                       (~b /\ ~holds v (a0 --> a1)
                        ==> {robinson} |-- (a0 --> a1) --> False)) [190]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),158;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False))) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 q /\ FV q = {}
                    ==> (b /\ holds v q ==> {robinson} |-- q) /\
                        (~b /\ ~holds v q
                         ==> {robinson} |-- q --> False)))
          ==> (!p'.
                   complexity p' <
                   2 * (complexity p + complexity q) + 9
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((sigmapi b 1 p /\ sigmapi (~b) 1 p) /\
                    sigmapi b 1 q /\
                    sigmapi (~b) 1 q) /\
                   FV (p <-> q) = {}
                   ==> (b /\ holds v (p <-> q)
                        ==> {robinson} |-- p <-> q) /\
                       (~b /\ ~holds v (p <-> q)
                        ==> {robinson} |-- (p <-> q) --> False)) [191]
      proof
        let p q be form;
        (!p'.
             complexity p' < 2 * (complexity p + complexity q) + 9
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 ((sigmapi b 1 p /\ sigmapi (~b) 1 p) /\
                  sigmapi b 1 q /\
                  sigmapi (~b) 1 q) /\
                 FV (p <-> q) = {}
                 ==> (b /\ holds v (p <-> q)
                      ==> {robinson} |-- p <-> q) /\
                     (~b /\ ~holds v (p <-> q)
                      ==> {robinson} |-- (p <-> q) --> False)) [192]
        proof
          assume !p'.
                     complexity p' <
                     2 * (complexity p + complexity q) + 9
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [193];
          !b.
              ((sigmapi b 1 p /\ sigmapi (~b) 1 p) /\
               sigmapi b 1 q /\
               sigmapi (~b) 1 q) /\
              FV (p <-> q) = {}
              ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                  (~b /\ ~holds v (p <-> q)
                   ==> {robinson} |-- (p <-> q) --> False) [194]
          proof
            let b be bool;
            FV q = {}
            ==> FV p = {}
            ==> sigmapi (~b) 1 q
            ==> sigmapi b 1 q
            ==> sigmapi (~b) 1 p
            ==> sigmapi b 1 p
            ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                (~b /\ ~holds v (p <-> q)
                 ==> {robinson} |-- (p <-> q) --> False) [195]
            proof
              assume FV q = {} [196];
              assume FV p = {} [197];
              assume sigmapi (~b) 1 q [198];
              assume sigmapi b 1 q [199];
              assume sigmapi (~b) 1 p [200];
              assume sigmapi b 1 p [201];
              holds v p = holds v q
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (holds v p ==> {robinson} |-- p)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> (holds v q ==> {robinson} |-- q)
              ==> {robinson} |--
                  ((p --> q) --> (q --> p) --> False) --> False [202]
              proof
                assume holds v p = holds v q [203];
                assume ~holds v p ==> {robinson} |-- p --> False [204];
                assume holds v p ==> {robinson} |-- p [205];
                assume ~holds v q ==> {robinson} |-- q --> False [206];
                assume holds v q ==> {robinson} |-- q [207];
                {robinson} |-- p --> False \/ {robinson} |-- q [208]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,207,206,205,204,203;
                {robinson} |-- q --> False \/ {robinson} |-- p [209]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,207,206,205,204,203;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CANONIZE_TAC),201,200,199,198,197,196,207,206,205,204,203,208,209;
              (holds v q ==> {robinson} |-- q)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> (holds v p ==> {robinson} |-- p)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> holds v p = holds v q
              ==> {robinson} |--
                  ((p --> q) --> (q --> p) --> False) --> False [210]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),201,200,199,198,197,196,202;
              (T /\ holds v q ==> {robinson} |-- q) /\
              (~T /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~T /\ holds v q ==> {robinson} |-- q) /\
                  (T /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (T /\ holds v p ==> {robinson} |-- p) /\
                  (~T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (~T /\ holds v p ==> {robinson} |-- p) /\
                  (T /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (T /\ holds v p = holds v q
                   ==> {robinson} |--
                       ((p --> q) --> (q --> p) --> False) --> False) /\
                  (~T /\ ~(holds v p = holds v q)
                   ==> {robinson} |-- (p --> q) --> (q --> p) --> False) [211]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),201,200,199,198,197,196,210;
              ~(holds v p = holds v q)
              ==> (holds v p ==> {robinson} |-- p)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (holds v q ==> {robinson} |-- q)
              ==> (~holds v q ==> {robinson} |-- q --> False)
              ==> {robinson} |-- (p --> q) --> (q --> p) --> False [212]
              proof
                assume ~(holds v p = holds v q) [213];
                assume holds v p ==> {robinson} |-- p [214];
                assume ~holds v p ==> {robinson} |-- p --> False [215];
                assume holds v q ==> {robinson} |-- q [216];
                assume ~holds v q ==> {robinson} |-- q --> False [217];
                ~holds v q ==> holds v p ==> {robinson} |-- p [218]
                proof
                  assume ~holds v q [219];
                  assume holds v p [220];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,217,216,215,214,220,219;
                ~holds v q
                ==> holds v p
                ==> {robinson} |-- q --> False \/ {robinson} |-- False [221]
                proof
                  assume ~holds v q [222];
                  assume holds v p [223];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,217,216,215,214,223,222;
                holds v q ==> ~holds v p ==> {robinson} |-- q [224]
                proof
                  assume holds v q [225];
                  assume ~holds v p [226];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,217,216,215,214,226,225;
                holds v q
                ==> ~holds v p
                ==> {robinson} |-- p --> False \/ {robinson} |-- False [227]
                proof
                  assume holds v q [228];
                  assume ~holds v p [229];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),201,200,199,198,197,196,217,216,215,214,229,228;
                {robinson} |-- (p --> q) --> False \/
                {robinson} |-- (q --> p) --> False [230]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (TRY
  (then_
     (then_
        (FIRST_X_ASSUM
           ((o) MATCH_MP_TAC
              (MATCH_MP
                 (TAUT
                    (parse_term
                       "~(p <=> q) ==> (p /\\ ~q ==> r) /\\ (~p /\\ q ==> s) ==> r \\/ s")))))
        (REPEAT STRIP_TAC)) CANONIZE_TAC)),201,200,199,198,197,196,217,216,215,214,213,218,221,224,227;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CANONIZE_TAC),201,200,199,198,197,196,217,216,215,214,213,230;
              (~holds v q ==> {robinson} |-- q --> False)
              ==> (holds v q ==> {robinson} |-- q)
              ==> (~holds v p ==> {robinson} |-- p --> False)
              ==> (holds v p ==> {robinson} |-- p)
              ==> ~(holds v p = holds v q)
              ==> {robinson} |-- (p --> q) --> (q --> p) --> False [231]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),201,200,199,198,197,196,212;
              (F /\ holds v q ==> {robinson} |-- q) /\
              (~F /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~F /\ holds v q ==> {robinson} |-- q) /\
                  (F /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (F /\ holds v p ==> {robinson} |-- p) /\
                  (~F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (~F /\ holds v p ==> {robinson} |-- p) /\
                  (F /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (F /\ holds v p = holds v q
                   ==> {robinson} |--
                       ((p --> q) --> (q --> p) --> False) --> False) /\
                  (~F /\ ~(holds v p = holds v q)
                   ==> {robinson} |-- (p --> q) --> (q --> p) --> False) [232]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),201,200,199,198,197,196,231;
              (b /\ holds v q ==> {robinson} |-- q) /\
              (~b /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (~b /\ holds v q ==> {robinson} |-- q) /\
                  (b /\ ~holds v q ==> {robinson} |-- q --> False)
              ==> (b /\ holds v p ==> {robinson} |-- p) /\
                  (~b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (~b /\ holds v p ==> {robinson} |-- p) /\
                  (b /\ ~holds v p ==> {robinson} |-- p --> False)
              ==> (b /\ holds v p = holds v q
                   ==> {robinson} |--
                       ((p --> q) --> (q --> p) --> False) --> False) /\
                  (~b /\ ~(holds v p = holds v q)
                   ==> {robinson} |-- (p --> q) --> (q --> p) --> False) [233]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),201,200,199,198,197,196,211,232;
              (sigmapi b 1 q
               ==> (b /\ holds v q ==> {robinson} |-- q) /\
                   (~b /\ ~holds v q ==> {robinson} |-- q --> False))
              ==> (sigmapi (~b) 1 q
                   ==> (~b /\ holds v q ==> {robinson} |-- q) /\
                       (~ ~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False))
              ==> (sigmapi (~b) 1 p
                   ==> (~b /\ holds v p ==> {robinson} |-- p) /\
                       (~ ~b /\ ~holds v p
                        ==> {robinson} |-- p --> False))
              ==> (b /\ holds v p = holds v q
                   ==> {robinson} |--
                       ((p --> q) --> (q --> p) --> False) --> False) /\
                  (~b /\ ~(holds v p = holds v q)
                   ==> {robinson} |-- (p --> q) --> (q --> p) --> False) [234]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),201,200,199,198,197,196,233;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v p = holds v q
                   ==> {robinson} |--
                       ((p --> q) --> (q --> p) --> False) --> False) /\
                  (~b /\ ~(holds v p = holds v q)
                   ==> {robinson} |-- (p --> q) --> (q --> p) --> False) [235]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN
     (fun th ->
        then_ (MP_TAC (SPEC (parse_term "~b") th))
          (MP_TAC (SPEC (parse_term "b:bool") th))))),201,200,199,198,197,196,234;
              (!b.
                   sigmapi b 1 p
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) /\
              (!b.
                   sigmapi b 1 q
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                  (~b /\ ~holds v (p <-> q)
                   ==> {robinson} |-- (p <-> q) --> False) [236]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [holds; canonize_clauses]),201,200,199,198,197,196,235;
              (complexity p < 2 * (complexity p + complexity q) + 9
               ==> (!b.
                        sigmapi b 1 p /\ FV p = {}
                        ==> (b /\ holds v p ==> {robinson} |-- p) /\
                            (~b /\ ~holds v p
                             ==> {robinson} |-- p --> False)))
              ==> (!b.
                       sigmapi b 1 q /\ FV q = {}
                       ==> (b /\ holds v q ==> {robinson} |-- q) /\
                           (~b /\ ~holds v q
                            ==> {robinson} |-- q --> False))
              ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                  (~b /\ ~holds v (p <-> q)
                   ==> {robinson} |-- (p <-> q) --> False) [237]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ASM_REWRITE_TAC [IMP_IMP]]),201,200,199,198,197,196,236;
              (!b.
                   sigmapi b 1 q /\ FV q = {}
                   ==> (b /\ holds v q ==> {robinson} |-- q) /\
                       (~b /\ ~holds v q
                        ==> {robinson} |-- q --> False))
              ==> (complexity p < 2 * (complexity p + complexity q) + 9
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                  (~b /\ ~holds v (p <-> q)
                   ==> {robinson} |-- (p <-> q) --> False) [238]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q ==> r <=> q ==> p ==> r")]),201,200,199,198,197,196,237;
              (complexity q < 2 * (complexity p + complexity q) + 9
               ==> (!b.
                        sigmapi b 1 q /\ FV q = {}
                        ==> (b /\ holds v q ==> {robinson} |-- q) /\
                            (~b /\ ~holds v q
                             ==> {robinson} |-- q --> False)))
              ==> (complexity p < 2 * (complexity p + complexity q) + 9
                   ==> (!b.
                            sigmapi b 1 p /\ FV p = {}
                            ==> (b /\ holds v p ==> {robinson} |-- p) /\
                                (~b /\ ~holds v p
                                 ==> {robinson} |-- p --> False)))
              ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                  (~b /\ ~holds v (p <-> q)
                   ==> {robinson} |-- (p <-> q) --> False) [239]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; ALL_TAC]),201,200,199,198,197,196,238;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:form") th))
       (MP_TAC (SPEC (parse_term "q:form") th)))),193,201,200,199,198,197,196,239;
            ((sigmapi b 1 p /\ sigmapi (~b) 1 p) /\
             sigmapi b 1 q /\
             sigmapi (~b) 1 q) /\
            FV p = {} /\
            FV q = {}
            ==> (b /\ holds v (p <-> q) ==> {robinson} |-- p <-> q) /\
                (~b /\ ~holds v (p <-> q)
                 ==> {robinson} |-- (p <-> q) --> False) [240]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),193,195;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV; EMPTY_UNION]),193,240;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),193,194;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),192;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a0 /\ FV a0 = {}
                    ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                        (~b /\ ~holds v a0
                         ==> {robinson} |-- a0 --> False))) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' <
                   2 * (complexity a0 + complexity a1) + 9
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                    sigmapi b 1 a1 /\
                    sigmapi (~b) 1 a1) /\
                   FV (a0 <-> a1) = {}
                   ==> (b /\ holds v (a0 <-> a1)
                        ==> {robinson} |-- a0 <-> a1) /\
                       (~b /\ ~holds v (a0 <-> a1)
                        ==> {robinson} |-- (a0 <-> a1) --> False)) [241]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),191;
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 6
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 && a1) = {}
                    ==> (b /\ holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1) /\
                        (~b /\ ~holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 16
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 || a1) = {}
                    ==> (b /\ holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1) /\
                        (~b /\ ~holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 --> a1) = {}
                    ==> (b /\ holds v (a0 --> a1)
                         ==> {robinson} |-- a0 --> a1) /\
                        (~b /\ ~holds v (a0 --> a1)
                         ==> {robinson} |-- (a0 --> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' <
                    2 * (complexity a0 + complexity a1) + 9
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                     sigmapi b 1 a1 /\
                     sigmapi (~b) 1 a1) /\
                    FV (a0 <-> a1) = {}
                    ==> (b /\ holds v (a0 <-> a1)
                         ==> {robinson} |-- a0 <-> a1) /\
                        (~b /\ ~holds v (a0 <-> a1)
                         ==> {robinson} |-- (a0 <-> a1) --> False))) [242]
        by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),119,157,190,241;
      !x p.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False)))
          ==> (!p'.
                   complexity p' < complexity p + 1
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((~b \/
                     (?q t.
                          (p = V x << t --> q \/ p = V x <<= t --> q) /\
                          ~(x IN FVT t))) /\
                    sigmapi b 1 p) /\
                   FV (!! x p) = {}
                   ==> (b /\ holds v (!! x p)
                        ==> {robinson} |-- !! x p) /\
                       (~b /\ ~holds v (!! x p)
                        ==> {robinson} |-- !! x p --> False)) [243]
      proof
        let x be num;
        let p be form;
        (!p'.
             complexity p' < complexity p + 1
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 ((~b \/
                   (?q t.
                        (p = V x << t --> q \/ p = V x <<= t --> q) /\
                        ~(x IN FVT t))) /\
                  sigmapi b 1 p) /\
                 FV (!! x p) = {}
                 ==> (b /\ (!a. holds ((x |-> a) v) p)
                      ==> {robinson} |-- !! x p) /\
                     (~b /\ ~(!a. holds ((x |-> a) v) p)
                      ==> {robinson} |-- !! x p --> False)) [244]
        proof
          assume !p'.
                     complexity p' < complexity p + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [245];
          !b.
              ((~b \/
                (?q t.
                     (p = V x << t --> q \/ p = V x <<= t --> q) /\
                     ~(x IN FVT t))) /\
               sigmapi b 1 p) /\
              FV (!! x p) = {}
              ==> (b /\ (!a. holds ((x |-> a) v) p)
                   ==> {robinson} |-- !! x p) /\
                  (~b /\ ~(!a. holds ((x |-> a) v) p)
                   ==> {robinson} |-- !! x p --> False) [246]
          proof
            let b be bool;
            !q t.
                (p = V x << t --> q \/ p = V x <<= t --> q) /\
                ~(x IN FVT t)
                ==> sigmapi T 1 p /\
                    FV p DELETE x = {} /\
                    (!a. holds ((x |-> a) v) p)
                ==> {robinson} |-- !! x p [247]
            proof
              let q be form;
              let t be term;
              ~(x IN FVT t)
              ==> (!p'.
                       complexity p' < complexity (V x << t --> q) + 1
                       ==> (!b.
                                sigmapi b 1 p' /\ FV p' = {}
                                ==> (b /\ holds v p'
                                     ==> {robinson} |-- p') /\
                                    (~b /\ ~holds v p'
                                     ==> {robinson} |-- p' --> False)))
              ==> sigmapi T 1 (V x << t --> q) /\
                  FV (V x << t --> q) DELETE x = {} /\
                  (!a. holds ((x |-> a) v) (V x << t --> q))
              ==> {robinson} |-- !! x (V x << t --> q) [248]
              proof
                assume ~(x IN FVT t) [249];
                assume !p'.
                           complexity p' <
                           complexity (V x << t --> q) + 1
                           ==> (!b.
                                    sigmapi b 1 p' /\ FV p' = {}
                                    ==> (b /\ holds v p'
                                         ==> {robinson} |-- p') /\
                                        (~b /\ ~holds v p'
                                         ==> {robinson} |--
                                             p' --> False)) [250];
                FVT t = {}
                ==> sigmapi T 1 q /\
                    ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                    (!a.
                         termval ((x |-> a) v) (V x) <
                         termval ((x |-> a) v) t
                         ==> holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (V x << t --> q) [251]
                proof
                  assume FVT t = {} [252];
                  FV q SUBSET {x}
                  ==> sigmapi T 1 q /\
                      ((FVT (V x) UNION FVT t) UNION FV q) DELETE x =
                      {} /\
                      (!a.
                           termval ((x |-> a) v) (V x) <
                           termval ((x |-> a) v) t
                           ==> holds ((x |-> a) v) q)
                  ==> {robinson} |-- !! x (V x << t --> q) [253]
                  proof
                    assume FV q SUBSET {x} [254];
                    sigmapi T 1 q
                    ==> (!a.
                             termval ((x |-> a) v) (V x) <
                             termval ((x |-> a) v) t
                             ==> holds ((x |-> a) v) q)
                    ==> {robinson} |-- !! x (V x << t --> q) [255]
                    proof
                      assume sigmapi T 1 q [256];
                      !n.
                          termval v t = n
                          ==> (!a.
                                   termval ((x |-> a) v) (V x) <
                                   termval ((x |-> a) v) t
                                   ==> holds ((x |-> a) v) q)
                          ==> {robinson} |-- !! x (V x << t --> q) [257]
                      proof
                        let n be num;
                        assume termval v t = n [258];
                        (!a. a < n ==> holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (V x << t --> q) [259]
                        proof
                          assume !a. a < n ==> holds ((x |-> a) v) q [260];
                          !m.
                              m < n
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [261]
                          proof
                            let m be num;
                            m < n
                            ==> {robinson} |--
                                formsubst (x |=> numeral m) q [262]
                            proof
                              assume m < n [263];
                              !y.
                                  y IN FV q
                                  ==> (x |-> m) v y =
                                      (termval v o (x |=> numeral m)) y [264]
                              proof
                                let y be num;
                                y = x
                                ==> y IN FV q
                                ==> (x |-> m) v y =
                                    (termval v o (x |=> numeral m)) y [265]
                                proof
                                  assume y = x [266];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL]),249,252,254,256,258,263,266;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "y:num = x")) [ALL_TAC; ASM SET_TAC []]),249,252,254,256,258,263,265;
                              !x'.
                                  x' IN FV q
                                  ==> (x |-> m) v x' =
                                      (termval v o (x |=> numeral m))
                                      x' [267]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),249,252,254,256,258,263,264;
                              holds ((x |-> m) v) q =
                              holds (termval v o (x |=> numeral m)) q [268]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),249,252,254,256,258,263,267;
                              holds ((x |-> m) v) q
                              ==> holds (termval v o (x |=> numeral m))
                                  q [269]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),249,252,254,256,258,263,268;
                              holds ((x |-> m) v) q
                              ==> holds v
                                  (formsubst (x |=> numeral m) q) [270]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST]),249,252,254,256,258,263,269;
                              (m < n ==> holds ((x |-> m) v) q)
                              ==> holds v
                                  (formsubst (x |=> numeral m) q) [271]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),249,252,254,256,258,263,270;
                              holds v (formsubst (x |=> numeral m) q) [272]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),249,252,254,256,258,260,263,271;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x then F else x' = y)} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [273]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),249,252,254,256,258,260,263,272;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x
                                         then x' IN FVT (numeral m)
                                         else x' IN FVT (V y))} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [274]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING]),249,252,254,256,258,260,263,273;
                              {x' | ?y.
                                        y IN FV q /\
                                        x' IN
                                        FVT
                                        (if y = x
                                         then numeral m
                                         else V y)} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [275]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND])),249,252,254,256,258,260,263,274;
                              FV (formsubst (x |=> numeral m) q) = {} /\
                              holds v (formsubst (x |=> numeral m) q) [276]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; ASSIGN]),249,252,254,256,258,260,263,275;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) q) /\
                               FV (formsubst (x |=> numeral m) q) = {}) /\
                              holds v (formsubst (x |=> numeral m) q) [277]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIGMAPI_FORMSUBST]),249,252,254,256,258,260,263,276;
                              ((sigmapi T 1
                                (formsubst (x |=> numeral m) q) /\
                                FV (formsubst (x |=> numeral m) q) = {}) /\
                               holds v (formsubst (x |=> numeral m) q)
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) q)
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [278]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),249,252,254,256,258,260,263,277;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) q) /\
                               FV (formsubst (x |=> numeral m) q) = {}
                               ==> (T /\
                                    holds v
                                    (formsubst (x |=> numeral m) q)
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m) q) /\
                                   (~T /\
                                    ~holds v
                                     (formsubst (x |=> numeral m) q)
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m) q -->
                                        False))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [279]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),249,252,254,256,258,260,263,278;
                              (complexity q <
                               (1 + complexity q + 1) + 1
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m) q) /\
                                        FV
                                        (formsubst (x |=> numeral m) q) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [280]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; DISCH_THEN ((o) MP_TAC (SPEC (parse_term "T")))]),249,252,254,256,258,260,263,279;
                              (complexity
                               (formsubst (x |=> numeral m) q) <
                               complexity (V x << t --> q) + 1
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m) q) /\
                                        FV
                                        (formsubst (x |=> numeral m) q) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [281]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complexity; COMPLEXITY_FORMSUBST]),249,252,254,256,258,260,263,280;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral m) q")))),250,249,252,254,256,258,260,263,281;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),250,249,252,254,256,258,260,262;
                          FVT t = {} /\
                          (!m.
                               m < termval v t
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) q) [282]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),250,249,252,254,256,258,260,261;
                          ?v.
                              FVT t = {} /\
                              (!m.
                                   m < termval v t
                                   ==> {robinson} |--
                                       formsubst (x |=> numeral m) q) [283]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->num")),250,249,252,254,256,258,260,282;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m < n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x << numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    GEN_TAC\n                                                                    INDUCT_TAC)\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"p:form\")))\n                                                                    DISCH_TAC)\n                                                                    (REWRITE_TAC\n                                                                    [numeral]))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [gen;\n                                                                    imp_trans;\n                                                                    ex_falso;\n                                                                    not_lt_0];\n                                                                    ALL_TAC])\n                                                                    (MATCH_MP_TAC\n                                                                    gen))\n                                                                    (MATCH_MP_TAC\n                                                                    num_cases_rule))\n                                                                  (EXISTS_TAC\n                                                                    (parse_term\n                                                                    \"x:num\")))\n                                                               CONJ_TAC)\n                                                            [then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (ONCE_REWRITE_TAC\n                                                                    [formsubst])\n                                                                    (MATCH_MP_TAC\n                                                                    add_assum))\n                                                                    (REWRITE_TAC\n                                                                    [\n                                                                    GSYM\n                                                                    numeral]))\n                                                                  (FIRST_X_ASSUM\n                                                                    MATCH_MP_TAC))\n                                                               ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (REWRITE_TAC\n                                                            [formsubst;\n                                                            termsubst;\n                                                            TERMSUBST_NUMERAL;\n                                                            ASSIGN]))\n                                                      (TRANS_TAC imp_trans\n                                                         (parse_term\n                                                            \"V x << numeral n\")))\n                                                   CONJ_TAC)\n                                                [MESON_TAC\n                                                   [suc_lt_eq; iff_imp1];\n                                                ALL_TAC])\n                                             (MATCH_MP_TAC spec_var))\n                                          (EXISTS_TAC (parse_term \"x:num\")))\n                                       (FIRST_X_ASSUM MATCH_MP_TAC))\n                                    (X_GEN_TAC (parse_term \"m:num\")))\n                                 DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"SUC m\")))))\n                           (ASM_REWRITE_TAC [LT_SUC])) (MATCH_MP_TAC EQ_IMP))\n                     AP_TERM_TAC)\n                  (W\n                     ((o)\n                        ((o)\n                           ((o) MP_TAC\n                              (PART_MATCH ((o) lhs rand)\n                                 FORMSUBST_FORMSUBST_SAME_NONE)) rand) snd)))\n               (REWRITE_TAC [FVT; FVT_NUMERAL])) (DISCH_THEN SUBST1_TAC))\n         (REWRITE_TAC [termsubst; ASSIGN; numeral]))) in\nlet lemma3 =\n  prove\n    ((parse_term\n        \"!v x t p.\\n          FVT t = {} /\\\\\\n          (!m. m < termval v t\\n               ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n          ==> {robinson} |-- !!x (V x << t --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n                           (FIRST_ASSUM\n                              ((o) ((o) MP_TAC (MATCH_MP spec_var))\n                                 (MATCH_MP lemma1))))\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n                     (MATCH_MP_TAC iff_imp1)) (MATCH_MP_TAC cong_lt))\n               (REWRITE_TAC [axiom_eqrefl]))\n            (MATCH_MP_TAC SIGMA1_COMPLETE_TERM)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma3"),250,249,252,254,256,258,260,283;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TERMVAL_VALMOD_OTHER; termval; VALMOD]),250,249,252,254,256,258,259;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = termval v t")),250,249,252,254,256,257;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC CONJUNCT2))),250,249,252,254,255;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FV(q) SUBSET {x}"))
  [ALL_TAC; ASM SET_TAC []]),250,249,252,253;
                sigmapi T 1 q /\
                ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                (!a.
                     termval ((x |-> a) v) (V x) <
                     termval ((x |-> a) v) t
                     ==> holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (V x << t --> q) [284]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FVT t = {}")) [ALL_TAC; ASM SET_TAC []]),250,249,251;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; FV; holds]),250,249,284;
              ~(x IN FVT t)
              ==> (!p'.
                       complexity p' < complexity (V x <<= t --> q) + 1
                       ==> (!b.
                                sigmapi b 1 p' /\ FV p' = {}
                                ==> (b /\ holds v p'
                                     ==> {robinson} |-- p') /\
                                    (~b /\ ~holds v p'
                                     ==> {robinson} |-- p' --> False)))
              ==> sigmapi T 1 (V x <<= t --> q) /\
                  FV (V x <<= t --> q) DELETE x = {} /\
                  (!a. holds ((x |-> a) v) (V x <<= t --> q))
              ==> {robinson} |-- !! x (V x <<= t --> q) [285]
              proof
                assume ~(x IN FVT t) [286];
                assume !p'.
                           complexity p' <
                           complexity (V x <<= t --> q) + 1
                           ==> (!b.
                                    sigmapi b 1 p' /\ FV p' = {}
                                    ==> (b /\ holds v p'
                                         ==> {robinson} |-- p') /\
                                        (~b /\ ~holds v p'
                                         ==> {robinson} |--
                                             p' --> False)) [287];
                FVT t = {}
                ==> sigmapi T 1 q /\
                    ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                    (!a.
                         termval ((x |-> a) v) (V x) <=
                         termval ((x |-> a) v) t
                         ==> holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (V x <<= t --> q) [288]
                proof
                  assume FVT t = {} [289];
                  FV q SUBSET {x}
                  ==> sigmapi T 1 q /\
                      ((FVT (V x) UNION FVT t) UNION FV q) DELETE x =
                      {} /\
                      (!a.
                           termval ((x |-> a) v) (V x) <=
                           termval ((x |-> a) v) t
                           ==> holds ((x |-> a) v) q)
                  ==> {robinson} |-- !! x (V x <<= t --> q) [290]
                  proof
                    assume FV q SUBSET {x} [291];
                    sigmapi T 1 q
                    ==> (!a.
                             termval ((x |-> a) v) (V x) <=
                             termval ((x |-> a) v) t
                             ==> holds ((x |-> a) v) q)
                    ==> {robinson} |-- !! x (V x <<= t --> q) [292]
                    proof
                      assume sigmapi T 1 q [293];
                      !n.
                          termval v t = n
                          ==> (!a.
                                   termval ((x |-> a) v) (V x) <=
                                   termval ((x |-> a) v) t
                                   ==> holds ((x |-> a) v) q)
                          ==> {robinson} |-- !! x (V x <<= t --> q) [294]
                      proof
                        let n be num;
                        assume termval v t = n [295];
                        (!a. a <= n ==> holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (V x <<= t --> q) [296]
                        proof
                          assume !a. a <= n ==> holds ((x |-> a) v) q [297];
                          !m.
                              m <= n
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [298]
                          proof
                            let m be num;
                            m <= n
                            ==> {robinson} |--
                                formsubst (x |=> numeral m) q [299]
                            proof
                              assume m <= n [300];
                              !y.
                                  y IN FV q
                                  ==> (x |-> m) v y =
                                      (termval v o (x |=> numeral m)) y [301]
                              proof
                                let y be num;
                                y = x
                                ==> y IN FV q
                                ==> (x |-> m) v y =
                                    (termval v o (x |=> numeral m)) y [302]
                                proof
                                  assume y = x [303];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL]),286,289,291,293,295,300,303;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "y:num = x")) [ALL_TAC; ASM SET_TAC []]),286,289,291,293,295,300,302;
                              !x'.
                                  x' IN FV q
                                  ==> (x |-> m) v x' =
                                      (termval v o (x |=> numeral m))
                                      x' [304]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),286,289,291,293,295,300,301;
                              holds ((x |-> m) v) q =
                              holds (termval v o (x |=> numeral m)) q [305]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),286,289,291,293,295,300,304;
                              holds ((x |-> m) v) q
                              ==> holds (termval v o (x |=> numeral m))
                                  q [306]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),286,289,291,293,295,300,305;
                              holds ((x |-> m) v) q
                              ==> holds v
                                  (formsubst (x |=> numeral m) q) [307]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST]),286,289,291,293,295,300,306;
                              (m <= n ==> holds ((x |-> m) v) q)
                              ==> holds v
                                  (formsubst (x |=> numeral m) q) [308]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),286,289,291,293,295,300,307;
                              holds v (formsubst (x |=> numeral m) q) [309]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),286,289,291,293,295,297,300,308;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x then F else x' = y)} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [310]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),286,289,291,293,295,297,300,309;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x
                                         then x' IN FVT (numeral m)
                                         else x' IN FVT (V y))} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [311]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING]),286,289,291,293,295,297,300,310;
                              {x' | ?y.
                                        y IN FV q /\
                                        x' IN
                                        FVT
                                        (if y = x
                                         then numeral m
                                         else V y)} =
                              {} /\
                              holds v (formsubst (x |=> numeral m) q) [312]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND])),286,289,291,293,295,297,300,311;
                              FV (formsubst (x |=> numeral m) q) = {} /\
                              holds v (formsubst (x |=> numeral m) q) [313]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; ASSIGN]),286,289,291,293,295,297,300,312;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) q) /\
                               FV (formsubst (x |=> numeral m) q) = {}) /\
                              holds v (formsubst (x |=> numeral m) q) [314]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIGMAPI_FORMSUBST]),286,289,291,293,295,297,300,313;
                              ((sigmapi T 1
                                (formsubst (x |=> numeral m) q) /\
                                FV (formsubst (x |=> numeral m) q) = {}) /\
                               holds v (formsubst (x |=> numeral m) q)
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) q)
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [315]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),286,289,291,293,295,297,300,314;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) q) /\
                               FV (formsubst (x |=> numeral m) q) = {}
                               ==> (T /\
                                    holds v
                                    (formsubst (x |=> numeral m) q)
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m) q) /\
                                   (~T /\
                                    ~holds v
                                     (formsubst (x |=> numeral m) q)
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m) q -->
                                        False))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [316]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),286,289,291,293,295,297,300,315;
                              (complexity q <
                               (1 + complexity q + 1) + 1
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m) q) /\
                                        FV
                                        (formsubst (x |=> numeral m) q) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [317]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; DISCH_THEN ((o) MP_TAC (SPEC (parse_term "T")))]),286,289,291,293,295,297,300,316;
                              (complexity
                               (formsubst (x |=> numeral m) q) <
                               complexity (V x <<= t --> q) + 1
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m) q) /\
                                        FV
                                        (formsubst (x |=> numeral m) q) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              q)
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 q -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) q [318]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complexity; COMPLEXITY_FORMSUBST]),286,289,291,293,295,297,300,317;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral m) q")))),287,286,289,291,293,295,297,300,318;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),287,286,289,291,293,295,297,299;
                          FVT t = {} /\
                          (!m.
                               m <= termval v t
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) q) [319]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),287,286,289,291,293,295,297,298;
                          ?v.
                              FVT t = {} /\
                              (!m.
                                   m <= termval v t
                                   ==> {robinson} |--
                                       formsubst (x |=> numeral m) q) [320]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->num")),287,286,289,291,293,295,297,319;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m < n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x << numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    GEN_TAC\n                                                                    INDUCT_TAC)\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"p:form\")))\n                                                                    DISCH_TAC)\n                                                                    (REWRITE_TAC\n                                                                    [numeral]))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [gen;\n                                                                    imp_trans;\n                                                                    ex_falso;\n                                                                    not_lt_0];\n                                                                    ALL_TAC])\n                                                                    (MATCH_MP_TAC\n                                                                    gen))\n                                                                    (MATCH_MP_TAC\n                                                                    num_cases_rule))\n                                                                  (EXISTS_TAC\n                                                                    (parse_term\n                                                                    \"x:num\")))\n                                                               CONJ_TAC)\n                                                            [then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (ONCE_REWRITE_TAC\n                                                                    [formsubst])\n                                                                    (MATCH_MP_TAC\n                                                                    add_assum))\n                                                                    (REWRITE_TAC\n                                                                    [\n                                                                    GSYM\n                                                                    numeral]))\n                                                                  (FIRST_X_ASSUM\n                                                                    MATCH_MP_TAC))\n                                                               ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (REWRITE_TAC\n                                                            [formsubst;\n                                                            termsubst;\n                                                            TERMSUBST_NUMERAL;\n                                                            ASSIGN]))\n                                                      (TRANS_TAC imp_trans\n                                                         (parse_term\n                                                            \"V x << numeral n\")))\n                                                   CONJ_TAC)\n                                                [MESON_TAC\n                                                   [suc_lt_eq; iff_imp1];\n                                                ALL_TAC])\n                                             (MATCH_MP_TAC spec_var))\n                                          (EXISTS_TAC (parse_term \"x:num\")))\n                                       (FIRST_X_ASSUM MATCH_MP_TAC))\n                                    (X_GEN_TAC (parse_term \"m:num\")))\n                                 DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"SUC m\")))))\n                           (ASM_REWRITE_TAC [LT_SUC])) (MATCH_MP_TAC EQ_IMP))\n                     AP_TERM_TAC)\n                  (W\n                     ((o)\n                        ((o)\n                           ((o) MP_TAC\n                              (PART_MATCH ((o) lhs rand)\n                                 FORMSUBST_FORMSUBST_SAME_NONE)) rand) snd)))\n               (REWRITE_TAC [FVT; FVT_NUMERAL])) (DISCH_THEN SUBST1_TAC))\n         (REWRITE_TAC [termsubst; ASSIGN; numeral]))) in\nlet lemma2 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m <= n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x <<= numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (MP_TAC\n                                 (ISPECL\n                                    [parse_term \"x:num\";\n                                    parse_term \"SUC n\";\n                                    parse_term \"p:form\"] lemma1)))\n                           (ASM_REWRITE_TAC [LT_SUC_LE])) DISCH_TAC)\n                     (MATCH_MP_TAC gen))\n                  (FIRST_ASSUM ((o) MP_TAC (MATCH_MP spec_var))))\n               (REWRITE_TAC [numeral]))\n            (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n         (MESON_TAC [iff_imp1; le_iff_lt]))) in\nlet lemma4 =\n  prove\n    ((parse_term\n        \"!v x t p.\\n          FVT t = {} /\\\\\\n          (!m. m <= termval v t\\n               ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n          ==> {robinson} |-- !!x (V x <<= t --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n                           (FIRST_ASSUM\n                              ((o) ((o) MP_TAC (MATCH_MP spec_var))\n                                 (MATCH_MP lemma2))))\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n                     (MATCH_MP_TAC iff_imp1)) (MATCH_MP_TAC cong_le))\n               (REWRITE_TAC [axiom_eqrefl]))\n            (MATCH_MP_TAC SIGMA1_COMPLETE_TERM)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma4"),287,286,289,291,293,295,297,320;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TERMVAL_VALMOD_OTHER; termval; VALMOD]),287,286,289,291,293,295,296;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = termval v t")),287,286,289,291,293,294;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC CONJUNCT2))),287,286,289,291,292;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FV(q) SUBSET {x}"))
  [ALL_TAC; ASM SET_TAC []]),287,286,289,290;
                sigmapi T 1 q /\
                ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                (!a.
                     termval ((x |-> a) v) (V x) <=
                     termval ((x |-> a) v) t
                     ==> holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (V x <<= t --> q) [321]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FVT t = {}")) [ALL_TAC; ASM SET_TAC []]),287,286,288;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; FV; holds]),287,286,321;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC) ASSUME_TAC)),245,248,285;
            (?q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\
                 ~(x IN FVT t))
            ==> sigmapi T 1 p /\
                FV p DELETE x = {} /\
                (!a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x p [322]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),245,247;
            (?q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\
                 ~(x IN FVT t)) /\
            sigmapi T 1 p /\
            FV p DELETE x = {} /\
            (!a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x p [323]
              by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),245,322;
            ((?q t.
                  (p = V x << t --> q \/ p = V x <<= t --> q) /\
                  ~(x IN FVT t)) /\
             sigmapi T 1 p) /\
            FV (!! x p) = {}
            ==> (!a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x p [324]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC; FV]),245,323;
            ((~T \/
              (?q t.
                   (p = V x << t --> q \/ p = V x <<= t --> q) /\
                   ~(x IN FVT t))) /\
             sigmapi T 1 p) /\
            FV (!! x p) = {}
            ==> (T /\ (!a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x p) /\
                (~T /\ ~(!a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x p --> False) [325]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),245,324;
            FV (!! x p) = {}
            ==> sigmapi F 1 p
            ==> ~(!a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x p --> False [326]
            proof
              assume FV (!! x p) = {} [327];
              assume sigmapi F 1 p [328];
              !n.
                  ~holds ((x |-> n) v) p
                  ==> {robinson} |-- !! x p --> False [329]
              proof
                let n be num;
                ~holds ((x |-> n) v) p
                ==> {robinson} |-- !! x p --> False [330]
                proof
                  assume ~holds ((x |-> n) v) p [331];
                  FV p = {}
                  ==> {x' | ?y.
                                y IN FV p /\
                                x' IN FVT ((x |=> numeral n) y)} =
                      {} [332]
                  proof
                    assume FV p = {} [333];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC
  [NOT_IN_EMPTY; IN_SING; EMPTY_GSPEC; ASSIGN; UNWIND_THM2; FVT_NUMERAL]),328,331,333;
                  FV p = {x}
                  ==> {x' | ?y.
                                y IN FV p /\
                                x' IN FVT ((x |=> numeral n) y)} =
                      {} [334]
                  proof
                    assume FV p = {x} [335];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC
  [NOT_IN_EMPTY; IN_SING; EMPTY_GSPEC; ASSIGN; UNWIND_THM2; FVT_NUMERAL]),328,331,335;
                  FV p = {} \/ FV p = {x}
                  ==> {x' | ?y.
                                y IN FV p /\
                                x' IN FVT ((x |=> numeral n) y)} =
                      {} [336]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),328,331,332,334;
                  FV (!! x p) = {}
                  ==> FV (formsubst (x |=> numeral n) p) = {} [337]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [FV;
  FORMSUBST_FV;
  SET_RULE (parse_term "s DELETE a = {} <=> s = {} \\/ s = {a}")]),328,331,336;
                  FV (formsubst (x |=> numeral n) p) = {} [338]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "FV (!! x p) = {}")),328,327,331,337;
                  FV p DELETE x = {}
                  ==> (!x'.
                           x' IN FV p
                           ==> (termval v o (x |=> numeral n)) x' =
                               (x |-> n) v x') [339]
                  proof
                    assume FV p DELETE x = {} [340];
                    !y.
                        y IN FV p
                        ==> (termval v o (x |=> numeral n)) y =
                            (x |-> n) v y [341]
                    proof
                      let y be num;
                      y = x
                      ==> y IN FV p
                      ==> (termval v o (x |=> numeral n)) y =
                          (x |-> n) v y [342]
                      proof
                        assume y = x [343];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [o_THM; ASSIGN; VALMOD; TERMVAL_NUMERAL]),328,340,343;
                      ~(y = x)
                      ==> y IN FV p
                      ==> (termval v o (x |=> numeral n)) y =
                          (x |-> n) v y [344]
                      proof
                        assume ~(y = x) [345];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),328,340,345;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "y:num = x")),328,340,342,344;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "y:num")),328,340,341;
                  !x'.
                      x' IN FV p
                      ==> (termval v o (x |=> numeral n)) x' =
                          (x |-> n) v x' [346]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FV])),328,327,339;
                  holds (termval v o (x |=> numeral n)) p =
                  holds ((x |-> n) v) p [347]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),328,327,346;
                  holds (termval v o (x |=> numeral n)) p
                  ==> holds ((x |-> n) v) p [348]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),328,327,347;
                  ~holds ((x |-> n) v) p
                  ==> ~holds v (formsubst (x |=> numeral n) p) [349]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST; CONTRAPOS_THM]),328,327,348;
                  ~holds v (formsubst (x |=> numeral n) p) [350]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~holds((x |-> n) v) p")),328,327,331,349;
                  FV (formsubst (x |=> numeral n) p) = {} /\
                  ~holds v (formsubst (x |=> numeral n) p) [351]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),328,327,331,338,350;
                  (FV (formsubst (x |=> numeral n) p) = {} /\
                   ~holds v (formsubst (x |=> numeral n) p)
                   ==> {robinson} |--
                       formsubst (x |=> numeral n) p --> False)
                  ==> {robinson} |--
                      formsubst (x |=> numeral n) p --> False [352]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),328,327,331,351;
                  (sigmapi F 1 (formsubst (x |=> numeral n) p) /\
                   FV (formsubst (x |=> numeral n) p) = {}
                   ==> (F /\ holds v (formsubst (x |=> numeral n) p)
                        ==> {robinson} |--
                            formsubst (x |=> numeral n) p) /\
                       (~F /\ ~holds v (formsubst (x |=> numeral n) p)
                        ==> {robinson} |--
                            formsubst (x |=> numeral n) p --> False))
                  ==> {robinson} |--
                      formsubst (x |=> numeral n) p --> False [353]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SIGMAPI_FORMSUBST; IMP_IMP]),328,327,331,352;
                  (!b.
                       sigmapi b 1 (formsubst (x |=> numeral n) p) /\
                       FV (formsubst (x |=> numeral n) p) = {}
                       ==> (b /\
                            holds v (formsubst (x |=> numeral n) p)
                            ==> {robinson} |--
                                formsubst (x |=> numeral n) p) /\
                           (~b /\
                            ~holds v (formsubst (x |=> numeral n) p)
                            ==> {robinson} |--
                                formsubst (x |=> numeral n) p --> False))
                  ==> {robinson} |--
                      formsubst (x |=> numeral n) p --> False [354]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "F")))),328,327,331,353;
                  (complexity (formsubst (x |=> numeral n) p) <
                   complexity p + 1
                   ==> (!b.
                            sigmapi b 1 (formsubst (x |=> numeral n) p) /\
                            FV (formsubst (x |=> numeral n) p) = {}
                            ==> (b /\
                                 holds v
                                 (formsubst (x |=> numeral n) p)
                                 ==> {robinson} |--
                                     formsubst (x |=> numeral n) p) /\
                                (~b /\
                                 ~holds v
                                  (formsubst (x |=> numeral n) p)
                                 ==> {robinson} |--
                                     formsubst (x |=> numeral n) p -->
                                     False)))
                  ==> {robinson} |--
                      formsubst (x |=> numeral n) p --> False [355]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEXITY_FORMSUBST; ARITH_RULE (parse_term "n < n + 1")]),328,327,331,354;
                  {robinson} |--
                  formsubst (x |=> numeral n) p --> False [356]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral n) p")))),245,328,327,331,355;
                  {robinson} |--
                  !! x p --> formsubst (x |=> numeral n) p /\
                  {robinson} |--
                  formsubst (x |=> numeral n) p --> False [357]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ispec]),245,328,327,331,356;
                  ?q.
                      {robinson} |-- !! x p --> q /\
                      {robinson} |-- q --> False [358]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "formsubst (x |=> numeral n) p")),245,328,327,331,357;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC imp_trans),245,328,327,331,358;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),245,328,327,330;
              !a.
                  ~holds ((x |-> a) v) p
                  ==> {robinson} |-- !! x p --> False [359]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),245,328,327,329;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; LEFT_IMP_EXISTS_THM]),245,328,327,359;
            sigmapi F 1 p /\ FV (!! x p) = {}
            ==> ~(!a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x p --> False [360]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),245,326;
            ((~F \/
              (?q t.
                   (p = V x << t --> q \/ p = V x <<= t --> q) /\
                   ~(x IN FVT t))) /\
             sigmapi F 1 p) /\
            FV (!! x p) = {}
            ==> (F /\ (!a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x p) /\
                (~F /\ ~(!a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x p --> False) [361]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),245,360;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),245,325,361;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),245,246;
        (!p'.
             complexity p' < complexity p + 1
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 ((~b \/
                   (?q t.
                        (p = V x << t --> q \/ p = V x <<= t --> q) /\
                        ~(x IN FVT t))) /\
                  sigmapi b 1 p) /\
                 FV (!! x p) = {}
                 ==> (b /\ holds v (!! x p) ==> {robinson} |-- !! x p) /\
                     (~b /\ ~holds v (!! x p)
                      ==> {robinson} |-- !! x p --> False)) [362]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [canonize_clauses; holds]),244;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),362;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' < complexity a1 + 1
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((~b \/
                     (?q t.
                          (a1 = V a0 << t --> q \/
                           a1 = V a0 <<= t --> q) /\
                          ~(a0 IN FVT t))) /\
                    sigmapi b 1 a1) /\
                   FV (!! a0 a1) = {}
                   ==> (b /\ holds v (!! a0 a1)
                        ==> {robinson} |-- !! a0 a1) /\
                       (~b /\ ~holds v (!! a0 a1)
                        ==> {robinson} |-- !! a0 a1 --> False)) [363]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),243;
      !x p.
          ((!p'.
                complexity p' < complexity p
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 p /\ FV p = {}
                    ==> (b /\ holds v p ==> {robinson} |-- p) /\
                        (~b /\ ~holds v p
                         ==> {robinson} |-- p --> False)))
          ==> (!p'.
                   complexity p' < complexity p + 8
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((b \/
                     (?q t.
                          (p = V x << t && q \/ p = V x <<= t && q) /\
                          ~(x IN FVT t))) /\
                    sigmapi b 1 p) /\
                   FV (?? x p) = {}
                   ==> (b /\ holds v (?? x p)
                        ==> {robinson} |-- ?? x p) /\
                       (~b /\ ~holds v (?? x p)
                        ==> {robinson} |-- ?? x p --> False)) [364]
      proof
        let x be num;
        let p be form;
        (!p'.
             complexity p' < complexity p + 8
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 ((b \/
                   (?q t.
                        (p = V x << t && q \/ p = V x <<= t && q) /\
                        ~(x IN FVT t))) /\
                  sigmapi b 1 p) /\
                 FV (?? x p) = {}
                 ==> (b /\ (?a. holds ((x |-> a) v) p)
                      ==> {robinson} |-- !! x (Not p) --> False) /\
                     (~b /\ ~(?a. holds ((x |-> a) v) p)
                      ==> {robinson} |-- !! x (Not p))) [365]
        proof
          assume !p'.
                     complexity p' < complexity p + 8
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)) [366];
          !b.
              ((b \/
                (?q t.
                     (p = V x << t && q \/ p = V x <<= t && q) /\
                     ~(x IN FVT t))) /\
               sigmapi b 1 p) /\
              FV (?? x p) = {}
              ==> (b /\ (?a. holds ((x |-> a) v) p)
                   ==> {robinson} |-- !! x (Not p) --> False) /\
                  (~b /\ ~(?a. holds ((x |-> a) v) p)
                   ==> {robinson} |-- !! x (Not p)) [367]
          proof
            let b be bool;
            FV p DELETE x = {}
            ==> sigmapi T 1 p
            ==> (?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) --> False [368]
            proof
              assume FV p DELETE x = {} [369];
              assume sigmapi T 1 p [370];
              !n.
                  holds ((x |-> n) v) p
                  ==> {robinson} |-- !! x (Not p) --> False [371]
              proof
                let n be num;
                assume holds ((x |-> n) v) p [372];
                complexity p + 3 < complexity p + 8 [373]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),370,369,372;
                !y.
                    y IN FV p
                    ==> (x |-> n) v y =
                        (termval v o (x |=> numeral n)) y [374]
                proof
                  let y be num;
                  y = x
                  ==> y IN FV p
                  ==> (x |-> n) v y = (termval v o (x |=> numeral n)) y [375]
                  proof
                    assume y = x [376];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [o_THM; ASSIGN; VALMOD; TERMVAL_NUMERAL]),370,369,376;
                  ~(y = x)
                  ==> y IN FV p
                  ==> (x |-> n) v y = (termval v o (x |=> numeral n)) y [377]
                  proof
                    assume ~(y = x) [378];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),370,369,378;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "y:num = x")),370,369,375,377;
                !x'.
                    x' IN FV p
                    ==> (x |-> n) v x' =
                        (termval v o (x |=> numeral n)) x' [379]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "y:num")),370,369,374;
                holds ((x |-> n) v) p =
                holds (termval v o (x |=> numeral n)) p [380]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),370,369,379;
                holds ((x |-> n) v) p
                ==> holds (termval v o (x |=> numeral n)) p [381]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),370,369,380;
                holds ((x |-> n) v) p
                ==> ~holds v (formsubst (x |=> numeral n) (Not p)) [382]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [formsubst; holds; HOLDS_FORMSUBST]),370,369,381;
                ~holds v (formsubst (x |=> numeral n) (Not p)) [383]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds ((x |-> n) v) p")),370,369,372,382;
                {x' | ?y. y IN FV p /\ (if y = x then F else x' = y)} =
                {} /\
                ~holds v (formsubst (x |=> numeral n) (Not p)) [384]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),370,369,372,383;
                {x' | ?y.
                          y IN FV (Not p) /\
                          (if y = x
                           then x' IN FVT (numeral n)
                           else x' IN FVT (V y))} =
                {} /\
                ~holds v (formsubst (x |=> numeral n) (Not p)) [385]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FVT_NUMERAL; NOT_IN_EMPTY; FVT; FV; IN_SING]),370,369,372,384;
                {x' | ?y.
                          y IN FV (Not p) /\
                          x' IN FVT (if y = x then numeral n else V y)} =
                {} /\
                ~holds v (formsubst (x |=> numeral n) (Not p)) [386]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND])),370,369,372,385;
                FV (formsubst (x |=> numeral n) (Not p)) = {} /\
                ~holds v (formsubst (x |=> numeral n) (Not p)) [387]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; ASSIGN]),370,369,372,386;
                {robinson} |--
                !! x (Not p) --> formsubst (x |=> numeral n) (Not p) [388]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ispec]),370,369,372;
                {robinson} |--
                formsubst (x |=> numeral n) (Not p) --> False
                ==> {robinson} |-- !! x (Not p) --> False [389]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)),370,369,372,388;
                (FV (formsubst (x |=> numeral n) (Not p)) = {} /\
                 ~holds v (formsubst (x |=> numeral n) (Not p))
                 ==> {robinson} |--
                     formsubst (x |=> numeral n) (Not p) --> False)
                ==> {robinson} |-- !! x (Not p) --> False [390]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),370,369,372,387,389;
                (sigmapi F 1 (formsubst (x |=> numeral n) (Not p)) /\
                 FV (formsubst (x |=> numeral n) (Not p)) = {}
                 ==> (F /\
                      holds v (formsubst (x |=> numeral n) (Not p))
                      ==> {robinson} |--
                          formsubst (x |=> numeral n) (Not p)) /\
                     (~F /\
                      ~holds v (formsubst (x |=> numeral n) (Not p))
                      ==> {robinson} |--
                          formsubst (x |=> numeral n) (Not p) --> False))
                ==> {robinson} |-- !! x (Not p) --> False [391]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [IMP_IMP; SIGMAPI_CLAUSES; SIGMAPI_FORMSUBST]),370,369,372,390;
                (!b.
                     sigmapi b 1 (formsubst (x |=> numeral n) (Not p)) /\
                     FV (formsubst (x |=> numeral n) (Not p)) = {}
                     ==> (b /\
                          holds v (formsubst (x |=> numeral n) (Not p))
                          ==> {robinson} |--
                              formsubst (x |=> numeral n) (Not p)) /\
                         (~b /\
                          ~holds v
                           (formsubst (x |=> numeral n) (Not p))
                          ==> {robinson} |--
                              formsubst (x |=> numeral n) (Not p) -->
                              False))
                ==> {robinson} |-- !! x (Not p) --> False [392]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "F")))),370,369,372,391;
                (complexity p + 3 < complexity p + 8
                 ==> (!b.
                          sigmapi b 1
                          (formsubst (x |=> numeral n) (Not p)) /\
                          FV (formsubst (x |=> numeral n) (Not p)) = {}
                          ==> (b /\
                               holds v
                               (formsubst (x |=> numeral n) (Not p))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral n) (Not p)) /\
                              (~b /\
                               ~holds v
                                (formsubst (x |=> numeral n) (Not p))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral n) (Not p) -->
                                   False)))
                ==> {robinson} |-- !! x (Not p) --> False [393]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),370,369,372,373,392;
                (complexity (formsubst (x |=> numeral n) (Not p)) <
                 complexity p + 8
                 ==> (!b.
                          sigmapi b 1
                          (formsubst (x |=> numeral n) (Not p)) /\
                          FV (formsubst (x |=> numeral n) (Not p)) = {}
                          ==> (b /\
                               holds v
                               (formsubst (x |=> numeral n) (Not p))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral n) (Not p)) /\
                              (~b /\
                               ~holds v
                                (formsubst (x |=> numeral n) (Not p))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral n) (Not p) -->
                                   False)))
                ==> {robinson} |-- !! x (Not p) --> False [394]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEXITY_FORMSUBST; complexity]),370,369,372,393;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral n) (Not p)")))),366,370,369,372,394;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n:num"))),366,370,369,371;
            sigmapi T 1 p /\ FV p DELETE x = {}
            ==> (?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) --> False [395]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),366,368;
            sigmapi T 1 p /\ FV (?? x p) = {}
            ==> (?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) --> False [396]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV]),366,395;
            ((T \/
              (?q t.
                   (p = V x << t && q \/ p = V x <<= t && q) /\
                   ~(x IN FVT t))) /\
             sigmapi T 1 p) /\
            FV (?? x p) = {}
            ==> (T /\ (?a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x (Not p) --> False) /\
                (~T /\ ~(?a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x (Not p)) [397]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),366,396;
            !q t.
                (p = V x << t && q \/ p = V x <<= t && q) /\
                ~(x IN FVT t)
                ==> sigmapi F 1 p /\
                    FV p DELETE x = {} /\
                    ~(?a. holds ((x |-> a) v) p)
                ==> {robinson} |-- !! x (Not p) [398]
            proof
              let q be form;
              let t be term;
              ~(x IN FVT t)
              ==> (!p'.
                       complexity p' < complexity (V x << t && q) + 8
                       ==> (!b.
                                sigmapi b 1 p' /\ FV p' = {}
                                ==> (b /\ holds v p'
                                     ==> {robinson} |-- p') /\
                                    (~b /\ ~holds v p'
                                     ==> {robinson} |-- p' --> False)))
              ==> sigmapi F 1 (V x << t && q) /\
                  FV (V x << t && q) DELETE x = {} /\
                  ~(?a. holds ((x |-> a) v) (V x << t && q))
              ==> {robinson} |-- !! x (Not (V x << t && q)) [399]
              proof
                assume ~(x IN FVT t) [400];
                assume !p'.
                           complexity p' <
                           complexity (V x << t && q) + 8
                           ==> (!b.
                                    sigmapi b 1 p' /\ FV p' = {}
                                    ==> (b /\ holds v p'
                                         ==> {robinson} |-- p') /\
                                        (~b /\ ~holds v p'
                                         ==> {robinson} |--
                                             p' --> False)) [401];
                FVT t = {}
                ==> sigmapi F 1 q /\
                    ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                    ~(?a.
                          termval ((x |-> a) v) (V x) <
                          termval ((x |-> a) v) t /\
                          holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (Not (V x << t && q)) [402]
                proof
                  assume FVT t = {} [403];
                  FV q SUBSET {x}
                  ==> sigmapi F 1 q /\
                      ((FVT (V x) UNION FVT t) UNION FV q) DELETE x =
                      {} /\
                      ~(?a.
                            termval ((x |-> a) v) (V x) <
                            termval ((x |-> a) v) t /\
                            holds ((x |-> a) v) q)
                  ==> {robinson} |-- !! x (Not (V x << t && q)) [404]
                  proof
                    assume FV q SUBSET {x} [405];
                    sigmapi F 1 q
                    ==> ~(?a.
                              termval ((x |-> a) v) (V x) <
                              termval ((x |-> a) v) t /\
                              holds ((x |-> a) v) q)
                    ==> {robinson} |-- !! x (Not (V x << t && q)) [406]
                    proof
                      assume sigmapi F 1 q [407];
                      !n.
                          termval v t = n
                          ==> ~(?a.
                                    termval ((x |-> a) v) (V x) <
                                    termval ((x |-> a) v) t /\
                                    holds ((x |-> a) v) q)
                          ==> {robinson} |-- !! x (Not (V x << t && q)) [408]
                      proof
                        let n be num;
                        assume termval v t = n [409];
                        (!a. a < n ==> ~holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (Not (V x << t && q)) [410]
                        proof
                          assume !a. a < n ==> ~holds ((x |-> a) v) q [411];
                          !m.
                              m < n
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [412]
                          proof
                            let m be num;
                            m < n
                            ==> {robinson} |--
                                formsubst (x |=> numeral m) (Not q) [413]
                            proof
                              assume m < n [414];
                              !y.
                                  y IN FV q
                                  ==> (termval v o (x |=> numeral m)) y =
                                      (x |-> m) v y [415]
                              proof
                                let y be num;
                                y = x
                                ==> y IN FV q
                                ==> (termval v o (x |=> numeral m)) y =
                                    (x |-> m) v y [416]
                                proof
                                  assume y = x [417];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL]),400,403,405,407,409,414,417;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "y:num = x")) [ALL_TAC; ASM SET_TAC []]),400,403,405,407,409,414,416;
                              !x'.
                                  x' IN FV q
                                  ==> (termval v o (x |=> numeral m))
                                      x' =
                                      (x |-> m) v x' [418]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),400,403,405,407,409,414,415;
                              holds (termval v o (x |=> numeral m)) q =
                              holds ((x |-> m) v) q [419]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),400,403,405,407,409,414,418;
                              holds (termval v o (x |=> numeral m)) q
                              ==> holds ((x |-> m) v) q [420]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),400,403,405,407,409,414,419;
                              ~holds ((x |-> m) v) q
                              ==> holds v
                                  (formsubst (x |=> numeral m) (Not q)) [421]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST; holds; CONTRAPOS_THM]),400,403,405,407,409,414,420;
                              (m < n ==> ~holds ((x |-> m) v) q)
                              ==> holds v
                                  (formsubst (x |=> numeral m) (Not q)) [422]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),400,403,405,407,409,414,421;
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [423]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),400,403,405,407,409,411,414,422;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x then F else x' = y)} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [424]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),400,403,405,407,409,411,414,423;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x
                                         then x' IN FVT (numeral m)
                                         else x' IN FVT (V y))} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [425]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING]),400,403,405,407,409,411,414,424;
                              {x' | ?y.
                                        y IN FV q /\
                                        x' IN
                                        FVT
                                        (if y = x
                                         then numeral m
                                         else V y)} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [426]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND])),400,403,405,407,409,411,414,425;
                              FV (formsubst (x |=> numeral m) (Not q)) =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [427]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; FV; ASSIGN]),400,403,405,407,409,411,414,426;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) (Not q)) /\
                               FV (formsubst (x |=> numeral m) (Not q)) =
                               {}) /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [428]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIGMAPI_FORMSUBST; SIGMAPI_CLAUSES]),400,403,405,407,409,411,414,427;
                              ((sigmapi T 1
                                (formsubst (x |=> numeral m) (Not q)) /\
                                FV
                                (formsubst (x |=> numeral m) (Not q)) =
                                {}) /\
                               holds v
                               (formsubst (x |=> numeral m) (Not q))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) (Not q))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [429]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),400,403,405,407,409,411,414,428;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) (Not q)) /\
                               FV (formsubst (x |=> numeral m) (Not q)) =
                               {}
                               ==> (T /\
                                    holds v
                                    (formsubst (x |=> numeral m)
                                    (Not q))
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m)
                                        (Not q)) /\
                                   (~T /\
                                    ~holds v
                                     (formsubst (x |=> numeral m)
                                     (Not q))
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m)
                                        (Not q) -->
                                        False))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [430]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),400,403,405,407,409,411,414,429;
                              (complexity q + 3 <
                               (1 + complexity q + 6) + 8
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m)
                                        (Not q)) /\
                                        FV
                                        (formsubst (x |=> numeral m)
                                        (Not q)) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q)) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q) -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [431]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; DISCH_THEN ((o) MP_TAC (SPEC (parse_term "T")))]),400,403,405,407,409,411,414,430;
                              (complexity
                               (formsubst (x |=> numeral m) (Not q)) <
                               complexity (V x << t && q) + 8
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m)
                                        (Not q)) /\
                                        FV
                                        (formsubst (x |=> numeral m)
                                        (Not q)) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q)) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q) -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [432]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complexity; COMPLEXITY_FORMSUBST]),400,403,405,407,409,411,414,431;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral m) (Not q)")))),401,400,403,405,407,409,411,414,432;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),401,400,403,405,407,409,411,413;
                          FVT t = {} /\
                          (!m.
                               m < termval v t
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) (Not q)) [433]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),401,400,403,405,407,409,411,412;
                          ?v.
                              FVT t = {} /\
                              (!m.
                                   m < termval v t
                                   ==> {robinson} |--
                                       formsubst (x |=> numeral m)
                                       (Not q)) [434]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->num")),401,400,403,405,407,409,411,433;
                          {robinson} |-- !! x (V x << t --> Not q) [435]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m < n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x << numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    GEN_TAC\n                                                                    INDUCT_TAC)\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"p:form\")))\n                                                                    DISCH_TAC)\n                                                                    (REWRITE_TAC\n                                                                    [numeral]))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [gen;\n                                                                    imp_trans;\n                                                                    ex_falso;\n                                                                    not_lt_0];\n                                                                    ALL_TAC])\n                                                                    (MATCH_MP_TAC\n                                                                    gen))\n                                                                    (MATCH_MP_TAC\n                                                                    num_cases_rule))\n                                                                  (EXISTS_TAC\n                                                                    (parse_term\n                                                                    \"x:num\")))\n                                                               CONJ_TAC)\n                                                            [then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (ONCE_REWRITE_TAC\n                                                                    [formsubst])\n                                                                    (MATCH_MP_TAC\n                                                                    add_assum))\n                                                                    (REWRITE_TAC\n                                                                    [\n                                                                    GSYM\n                                                                    numeral]))\n                                                                  (FIRST_X_ASSUM\n                                                                    MATCH_MP_TAC))\n                                                               ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (REWRITE_TAC\n                                                            [formsubst;\n                                                            termsubst;\n                                                            TERMSUBST_NUMERAL;\n                                                            ASSIGN]))\n                                                      (TRANS_TAC imp_trans\n                                                         (parse_term\n                                                            \"V x << numeral n\")))\n                                                   CONJ_TAC)\n                                                [MESON_TAC\n                                                   [suc_lt_eq; iff_imp1];\n                                                ALL_TAC])\n                                             (MATCH_MP_TAC spec_var))\n                                          (EXISTS_TAC (parse_term \"x:num\")))\n                                       (FIRST_X_ASSUM MATCH_MP_TAC))\n                                    (X_GEN_TAC (parse_term \"m:num\")))\n                                 DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"SUC m\")))))\n                           (ASM_REWRITE_TAC [LT_SUC])) (MATCH_MP_TAC EQ_IMP))\n                     AP_TERM_TAC)\n                  (W\n                     ((o)\n                        ((o)\n                           ((o) MP_TAC\n                              (PART_MATCH ((o) lhs rand)\n                                 FORMSUBST_FORMSUBST_SAME_NONE)) rand) snd)))\n               (REWRITE_TAC [FVT; FVT_NUMERAL])) (DISCH_THEN SUBST1_TAC))\n         (REWRITE_TAC [termsubst; ASSIGN; numeral]))) in\nlet lemma3 =\n  prove\n    ((parse_term\n        \"!v x t p.\\n          FVT t = {} /\\\\\\n          (!m. m < termval v t\\n               ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n          ==> {robinson} |-- !!x (V x << t --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n                           (FIRST_ASSUM\n                              ((o) ((o) MP_TAC (MATCH_MP spec_var))\n                                 (MATCH_MP lemma1))))\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n                     (MATCH_MP_TAC iff_imp1)) (MATCH_MP_TAC cong_lt))\n               (REWRITE_TAC [axiom_eqrefl]))\n            (MATCH_MP_TAC SIGMA1_COMPLETE_TERM)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma3"),401,400,403,405,407,409,411,434;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma5 =\n  prove\n    ((parse_term\n        \"!A x p q. A |-- !!x (p --> Not q) ==> A |-- !!x (Not(p && q))\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n               (FIRST_ASSUM ((o) MP_TAC (MATCH_MP spec_var))))\n            (REWRITE_TAC [canonize_clauses]))\n         (MESON_TAC [imp_trans; axiom_not; iff_imp1; iff_imp2]))) in\nMATCH_MP_TAC lemma5"),401,400,403,405,407,409,411,435;
                        ~(?a. a < n /\ holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (Not (V x << t && q)) [436]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),401,400,403,405,407,409,410;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TERMVAL_VALMOD_OTHER; termval; VALMOD]),401,400,403,405,407,409,436;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = termval v t")),401,400,403,405,407,408;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC CONJUNCT2))),401,400,403,405,406;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FV(q) SUBSET {x}"))
  [ALL_TAC; ASM SET_TAC []]),401,400,403,404;
                sigmapi F 1 q /\
                ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                ~(?a.
                      termval ((x |-> a) v) (V x) <
                      termval ((x |-> a) v) t /\
                      holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (Not (V x << t && q)) [437]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FVT t = {}")) [ALL_TAC; ASM SET_TAC []]),401,400,402;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; FV; holds]),401,400,437;
              ~(x IN FVT t)
              ==> (!p'.
                       complexity p' < complexity (V x <<= t && q) + 8
                       ==> (!b.
                                sigmapi b 1 p' /\ FV p' = {}
                                ==> (b /\ holds v p'
                                     ==> {robinson} |-- p') /\
                                    (~b /\ ~holds v p'
                                     ==> {robinson} |-- p' --> False)))
              ==> sigmapi F 1 (V x <<= t && q) /\
                  FV (V x <<= t && q) DELETE x = {} /\
                  ~(?a. holds ((x |-> a) v) (V x <<= t && q))
              ==> {robinson} |-- !! x (Not (V x <<= t && q)) [438]
              proof
                assume ~(x IN FVT t) [439];
                assume !p'.
                           complexity p' <
                           complexity (V x <<= t && q) + 8
                           ==> (!b.
                                    sigmapi b 1 p' /\ FV p' = {}
                                    ==> (b /\ holds v p'
                                         ==> {robinson} |-- p') /\
                                        (~b /\ ~holds v p'
                                         ==> {robinson} |--
                                             p' --> False)) [440];
                FVT t = {}
                ==> sigmapi F 1 q /\
                    ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                    ~(?a.
                          termval ((x |-> a) v) (V x) <=
                          termval ((x |-> a) v) t /\
                          holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (Not (V x <<= t && q)) [441]
                proof
                  assume FVT t = {} [442];
                  FV q SUBSET {x}
                  ==> sigmapi F 1 q /\
                      ((FVT (V x) UNION FVT t) UNION FV q) DELETE x =
                      {} /\
                      ~(?a.
                            termval ((x |-> a) v) (V x) <=
                            termval ((x |-> a) v) t /\
                            holds ((x |-> a) v) q)
                  ==> {robinson} |-- !! x (Not (V x <<= t && q)) [443]
                  proof
                    assume FV q SUBSET {x} [444];
                    sigmapi F 1 q
                    ==> ~(?a.
                              termval ((x |-> a) v) (V x) <=
                              termval ((x |-> a) v) t /\
                              holds ((x |-> a) v) q)
                    ==> {robinson} |-- !! x (Not (V x <<= t && q)) [445]
                    proof
                      assume sigmapi F 1 q [446];
                      !n.
                          termval v t = n
                          ==> ~(?a.
                                    termval ((x |-> a) v) (V x) <=
                                    termval ((x |-> a) v) t /\
                                    holds ((x |-> a) v) q)
                          ==> {robinson} |--
                              !! x (Not (V x <<= t && q)) [447]
                      proof
                        let n be num;
                        assume termval v t = n [448];
                        (!a. a <= n ==> ~holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (Not (V x <<= t && q)) [449]
                        proof
                          assume !a. a <= n ==> ~holds ((x |-> a) v) q [450];
                          !m.
                              m <= n
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [451]
                          proof
                            let m be num;
                            m <= n
                            ==> {robinson} |--
                                formsubst (x |=> numeral m) (Not q) [452]
                            proof
                              assume m <= n [453];
                              !y.
                                  y IN FV q
                                  ==> (termval v o (x |=> numeral m)) y =
                                      (x |-> m) v y [454]
                              proof
                                let y be num;
                                y = x
                                ==> y IN FV q
                                ==> (termval v o (x |=> numeral m)) y =
                                    (x |-> m) v y [455]
                                proof
                                  assume y = x [456];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL]),439,442,444,446,448,453,456;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "y:num = x")) [ALL_TAC; ASM SET_TAC []]),439,442,444,446,448,453,455;
                              !x'.
                                  x' IN FV q
                                  ==> (termval v o (x |=> numeral m))
                                      x' =
                                      (x |-> m) v x' [457]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),439,442,444,446,448,453,454;
                              holds (termval v o (x |=> numeral m)) q =
                              holds ((x |-> m) v) q [458]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),439,442,444,446,448,453,457;
                              holds (termval v o (x |=> numeral m)) q
                              ==> holds ((x |-> m) v) q [459]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),439,442,444,446,448,453,458;
                              ~holds ((x |-> m) v) q
                              ==> holds v
                                  (formsubst (x |=> numeral m) (Not q)) [460]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST; holds; CONTRAPOS_THM]),439,442,444,446,448,453,459;
                              (m <= n ==> ~holds ((x |-> m) v) q)
                              ==> holds v
                                  (formsubst (x |=> numeral m) (Not q)) [461]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),439,442,444,446,448,453,460;
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [462]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),439,442,444,446,448,450,453,461;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x then F else x' = y)} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [463]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),439,442,444,446,448,450,453,462;
                              {x' | ?y.
                                        y IN FV q /\
                                        (if y = x
                                         then x' IN FVT (numeral m)
                                         else x' IN FVT (V y))} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [464]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING]),439,442,444,446,448,450,453,463;
                              {x' | ?y.
                                        y IN FV q /\
                                        x' IN
                                        FVT
                                        (if y = x
                                         then numeral m
                                         else V y)} =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [465]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND])),439,442,444,446,448,450,453,464;
                              FV (formsubst (x |=> numeral m) (Not q)) =
                              {} /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [466]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; FV; ASSIGN]),439,442,444,446,448,450,453,465;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) (Not q)) /\
                               FV (formsubst (x |=> numeral m) (Not q)) =
                               {}) /\
                              holds v
                              (formsubst (x |=> numeral m) (Not q)) [467]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIGMAPI_FORMSUBST; SIGMAPI_CLAUSES]),439,442,444,446,448,450,453,466;
                              ((sigmapi T 1
                                (formsubst (x |=> numeral m) (Not q)) /\
                                FV
                                (formsubst (x |=> numeral m) (Not q)) =
                                {}) /\
                               holds v
                               (formsubst (x |=> numeral m) (Not q))
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) (Not q))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [468]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),439,442,444,446,448,450,453,467;
                              (sigmapi T 1
                               (formsubst (x |=> numeral m) (Not q)) /\
                               FV (formsubst (x |=> numeral m) (Not q)) =
                               {}
                               ==> (T /\
                                    holds v
                                    (formsubst (x |=> numeral m)
                                    (Not q))
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m)
                                        (Not q)) /\
                                   (~T /\
                                    ~holds v
                                     (formsubst (x |=> numeral m)
                                     (Not q))
                                    ==> {robinson} |--
                                        formsubst (x |=> numeral m)
                                        (Not q) -->
                                        False))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [469]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),439,442,444,446,448,450,453,468;
                              (complexity q + 3 <
                               (1 + complexity q + 6) + 8
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m)
                                        (Not q)) /\
                                        FV
                                        (formsubst (x |=> numeral m)
                                        (Not q)) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q)) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q) -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [470]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ARITH_TAC; DISCH_THEN ((o) MP_TAC (SPEC (parse_term "T")))]),439,442,444,446,448,450,453,469;
                              (complexity
                               (formsubst (x |=> numeral m) (Not q)) <
                               complexity (V x <<= t && q) + 8
                               ==> (!b.
                                        sigmapi b 1
                                        (formsubst (x |=> numeral m)
                                        (Not q)) /\
                                        FV
                                        (formsubst (x |=> numeral m)
                                        (Not q)) =
                                        {}
                                        ==> (b /\
                                             holds v
                                             (formsubst
                                              (x |=> numeral m)
                                             (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q)) /\
                                            (~b /\
                                             ~holds v
                                              (formsubst
                                               (x |=> numeral m)
                                              (Not q))
                                             ==> {robinson} |--
                                                 formsubst
                                                 (x |=> numeral m)
                                                 (Not q) -->
                                                 False)))
                              ==> {robinson} |--
                                  formsubst (x |=> numeral m) (Not q) [471]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complexity; COMPLEXITY_FORMSUBST]),439,442,444,446,448,450,453,470;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "formsubst (x |=> numeral m) (Not q)")))),440,439,442,444,446,448,450,453,471;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),440,439,442,444,446,448,450,452;
                          FVT t = {} /\
                          (!m.
                               m <= termval v t
                               ==> {robinson} |--
                                   formsubst (x |=> numeral m) (Not q)) [472]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),440,439,442,444,446,448,450,451;
                          ?v.
                              FVT t = {} /\
                              (!m.
                                   m <= termval v t
                                   ==> {robinson} |--
                                       formsubst (x |=> numeral m)
                                       (Not q)) [473]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->num")),440,439,442,444,446,448,450,472;
                          {robinson} |-- !! x (V x <<= t --> Not q) [474]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m < n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x << numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    GEN_TAC\n                                                                    INDUCT_TAC)\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"p:form\")))\n                                                                    DISCH_TAC)\n                                                                    (REWRITE_TAC\n                                                                    [numeral]))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [gen;\n                                                                    imp_trans;\n                                                                    ex_falso;\n                                                                    not_lt_0];\n                                                                    ALL_TAC])\n                                                                    (MATCH_MP_TAC\n                                                                    gen))\n                                                                    (MATCH_MP_TAC\n                                                                    num_cases_rule))\n                                                                  (EXISTS_TAC\n                                                                    (parse_term\n                                                                    \"x:num\")))\n                                                               CONJ_TAC)\n                                                            [then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (ONCE_REWRITE_TAC\n                                                                    [formsubst])\n                                                                    (MATCH_MP_TAC\n                                                                    add_assum))\n                                                                    (REWRITE_TAC\n                                                                    [\n                                                                    GSYM\n                                                                    numeral]))\n                                                                  (FIRST_X_ASSUM\n                                                                    MATCH_MP_TAC))\n                                                               ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (REWRITE_TAC\n                                                            [formsubst;\n                                                            termsubst;\n                                                            TERMSUBST_NUMERAL;\n                                                            ASSIGN]))\n                                                      (TRANS_TAC imp_trans\n                                                         (parse_term\n                                                            \"V x << numeral n\")))\n                                                   CONJ_TAC)\n                                                [MESON_TAC\n                                                   [suc_lt_eq; iff_imp1];\n                                                ALL_TAC])\n                                             (MATCH_MP_TAC spec_var))\n                                          (EXISTS_TAC (parse_term \"x:num\")))\n                                       (FIRST_X_ASSUM MATCH_MP_TAC))\n                                    (X_GEN_TAC (parse_term \"m:num\")))\n                                 DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"SUC m\")))))\n                           (ASM_REWRITE_TAC [LT_SUC])) (MATCH_MP_TAC EQ_IMP))\n                     AP_TERM_TAC)\n                  (W\n                     ((o)\n                        ((o)\n                           ((o) MP_TAC\n                              (PART_MATCH ((o) lhs rand)\n                                 FORMSUBST_FORMSUBST_SAME_NONE)) rand) snd)))\n               (REWRITE_TAC [FVT; FVT_NUMERAL])) (DISCH_THEN SUBST1_TAC))\n         (REWRITE_TAC [termsubst; ASSIGN; numeral]))) in\nlet lemma2 =\n  prove\n    ((parse_term\n        \"!x n p. (!m. m <= n ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n             ==> {robinson} |-- !!x (V x <<= numeral n --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (MP_TAC\n                                 (ISPECL\n                                    [parse_term \"x:num\";\n                                    parse_term \"SUC n\";\n                                    parse_term \"p:form\"] lemma1)))\n                           (ASM_REWRITE_TAC [LT_SUC_LE])) DISCH_TAC)\n                     (MATCH_MP_TAC gen))\n                  (FIRST_ASSUM ((o) MP_TAC (MATCH_MP spec_var))))\n               (REWRITE_TAC [numeral]))\n            (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n         (MESON_TAC [iff_imp1; le_iff_lt]))) in\nlet lemma4 =\n  prove\n    ((parse_term\n        \"!v x t p.\\n          FVT t = {} /\\\\\\n          (!m. m <= termval v t\\n               ==> {robinson} |-- formsubst (x |=> numeral m) p)\\n          ==> {robinson} |-- !!x (V x <<= t --> p)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n                           (FIRST_ASSUM\n                              ((o) ((o) MP_TAC (MATCH_MP spec_var))\n                                 (MATCH_MP lemma2))))\n                        (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] imp_trans)))\n                     (MATCH_MP_TAC iff_imp1)) (MATCH_MP_TAC cong_le))\n               (REWRITE_TAC [axiom_eqrefl]))\n            (MATCH_MP_TAC SIGMA1_COMPLETE_TERM)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma4"),440,439,442,444,446,448,450,473;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma5 =\n  prove\n    ((parse_term\n        \"!A x p q. A |-- !!x (p --> Not q) ==> A |-- !!x (Not(p && q))\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT STRIP_TAC) (MATCH_MP_TAC gen))\n               (FIRST_ASSUM ((o) MP_TAC (MATCH_MP spec_var))))\n            (REWRITE_TAC [canonize_clauses]))\n         (MESON_TAC [imp_trans; axiom_not; iff_imp1; iff_imp2]))) in\nMATCH_MP_TAC lemma5"),440,439,442,444,446,448,450,474;
                        ~(?a. a <= n /\ holds ((x |-> a) v) q)
                        ==> {robinson} |-- !! x (Not (V x <<= t && q)) [475]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),440,439,442,444,446,448,449;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TERMVAL_VALMOD_OTHER; termval; VALMOD]),440,439,442,444,446,448,475;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = termval v t")),440,439,442,444,446,447;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC CONJUNCT2))),440,439,442,444,445;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FV(q) SUBSET {x}"))
  [ALL_TAC; ASM SET_TAC []]),440,439,442,443;
                sigmapi F 1 q /\
                ((FVT (V x) UNION FVT t) UNION FV q) DELETE x = {} /\
                ~(?a.
                      termval ((x |-> a) v) (V x) <=
                      termval ((x |-> a) v) t /\
                      holds ((x |-> a) v) q)
                ==> {robinson} |-- !! x (Not (V x <<= t && q)) [476]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ (ASM_CASES_TAC (parse_term "FVT t = {}")) [ALL_TAC; ASM SET_TAC []]),440,439,441;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; FV; holds]),440,439,476;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC) ASSUME_TAC)),366,399,438;
            (?q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\
                 ~(x IN FVT t))
            ==> sigmapi F 1 p /\
                FV p DELETE x = {} /\
                ~(?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) [477]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),366,398;
            (?q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\
                 ~(x IN FVT t)) /\
            sigmapi F 1 p /\
            FV p DELETE x = {} /\
            ~(?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) [478]
              by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),366,477;
            ((?q t.
                  (p = V x << t && q \/ p = V x <<= t && q) /\
                  ~(x IN FVT t)) /\
             sigmapi F 1 p) /\
            FV (?? x p) = {}
            ==> ~(?a. holds ((x |-> a) v) p)
            ==> {robinson} |-- !! x (Not p) [479]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC; FV]),366,478;
            ((F \/
              (?q t.
                   (p = V x << t && q \/ p = V x <<= t && q) /\
                   ~(x IN FVT t))) /\
             sigmapi F 1 p) /\
            FV (?? x p) = {}
            ==> (F /\ (?a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x (Not p) --> False) /\
                (~F /\ ~(?a. holds ((x |-> a) v) p)
                 ==> {robinson} |-- !! x (Not p)) [480]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),366,479;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),366,397,480;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "b:bool")),366,367;
        (!p'.
             complexity p' < complexity p + 8
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 ((b \/
                   (?q t.
                        (p = V x << t && q \/ p = V x <<= t && q) /\
                        ~(x IN FVT t))) /\
                  sigmapi b 1 p) /\
                 FV (?? x p) = {}
                 ==> (b /\ holds v (?? x p) ==> {robinson} |-- ?? x p) /\
                     (~b /\ ~holds v (?? x p)
                      ==> {robinson} |-- ?? x p --> False)) [481]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [canonize_clauses; holds]),365;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),481;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 a1 /\ FV a1 = {}
                    ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                        (~b /\ ~holds v a1
                         ==> {robinson} |-- a1 --> False)))
          ==> (!p'.
                   complexity p' < complexity a1 + 8
                   ==> (!b.
                            sigmapi b 1 p' /\ FV p' = {}
                            ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                                (~b /\ ~holds v p'
                                 ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   ((b \/
                     (?q t.
                          (a1 = V a0 << t && q \/ a1 = V a0 <<= t && q) /\
                          ~(a0 IN FVT t))) /\
                    sigmapi b 1 a1) /\
                   FV (?? a0 a1) = {}
                   ==> (b /\ holds v (?? a0 a1)
                        ==> {robinson} |-- ?? a0 a1) /\
                       (~b /\ ~holds v (?? a0 a1)
                        ==> {robinson} |-- ?? a0 a1 --> False)) [482]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),364;
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [483]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),363,482;
      ((!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 6
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 && a1) = {}
                     ==> (b /\ holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1) /\
                         (~b /\ ~holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 16
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 || a1) = {}
                     ==> (b /\ holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1) /\
                         (~b /\ ~holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 --> a1) = {}
                     ==> (b /\ holds v (a0 --> a1)
                          ==> {robinson} |-- a0 --> a1) /\
                         (~b /\ ~holds v (a0 --> a1)
                          ==> {robinson} |-- (a0 --> a1) --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' <
                     2 * (complexity a0 + complexity a1) + 9
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                      sigmapi b 1 a1 /\
                      sigmapi (~b) 1 a1) /\
                     FV (a0 <-> a1) = {}
                     ==> (b /\ holds v (a0 <-> a1)
                          ==> {robinson} |-- a0 <-> a1) /\
                         (~b /\ ~holds v (a0 <-> a1)
                          ==> {robinson} |-- (a0 <-> a1) --> False)))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [484]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),242,483;
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi (~b) 1 a /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      ((!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 6
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 && a1) = {}
                     ==> (b /\ holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1) /\
                         (~b /\ ~holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 16
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 || a1) = {}
                     ==> (b /\ holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1) /\
                         (~b /\ ~holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 --> a1) = {}
                     ==> (b /\ holds v (a0 --> a1)
                          ==> {robinson} |-- a0 --> a1) /\
                         (~b /\ ~holds v (a0 --> a1)
                          ==> {robinson} |-- (a0 --> a1) --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' <
                     2 * (complexity a0 + complexity a1) + 9
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                      sigmapi b 1 a1 /\
                      sigmapi (~b) 1 a1) /\
                     FV (a0 <-> a1) = {}
                     ==> (b /\ holds v (a0 <-> a1)
                          ==> {robinson} |-- a0 <-> a1) /\
                         (~b /\ ~holds v (a0 <-> a1)
                          ==> {robinson} |-- (a0 <-> a1) --> False)))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [485]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),85,484;
      ((!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 === a1) = {}
                     ==> (b /\ holds v (a0 === a1)
                          ==> {robinson} |-- a0 === a1) /\
                         (~b /\ ~holds v (a0 === a1)
                          ==> {robinson} |-- a0 === a1 --> False))) /\
       (!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 << a1) = {}
                     ==> (b /\ holds v (a0 << a1)
                          ==> {robinson} |-- a0 << a1) /\
                         (~b /\ ~holds v (a0 << a1)
                          ==> {robinson} |-- a0 << a1 --> False))) /\
       (!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 <<= a1) = {}
                     ==> (b /\ holds v (a0 <<= a1)
                          ==> {robinson} |-- a0 <<= a1) /\
                         (~b /\ ~holds v (a0 <<= a1)
                          ==> {robinson} |-- a0 <<= a1 --> False)))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi (~b) 1 a /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      ((!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 6
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 && a1) = {}
                     ==> (b /\ holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1) /\
                         (~b /\ ~holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 16
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 || a1) = {}
                     ==> (b /\ holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1) /\
                         (~b /\ ~holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 --> a1) = {}
                     ==> (b /\ holds v (a0 --> a1)
                          ==> {robinson} |-- a0 --> a1) /\
                         (~b /\ ~holds v (a0 --> a1)
                          ==> {robinson} |-- (a0 --> a1) --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' <
                     2 * (complexity a0 + complexity a1) + 9
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                      sigmapi b 1 a1 /\
                      sigmapi (~b) 1 a1) /\
                     FV (a0 <-> a1) = {}
                     ==> (b /\ holds v (a0 <-> a1)
                          ==> {robinson} |-- a0 <-> a1) /\
                         (~b /\ ~holds v (a0 <-> a1)
                          ==> {robinson} |-- (a0 <-> a1) --> False)))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [486]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),69,485;
      (((!p'.
             complexity p' < 1
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 FV False = {}
                 ==> (b /\ holds v False ==> {robinson} |-- False) /\
                     (~b /\ ~holds v False
                      ==> {robinson} |-- False --> False))) /\
       ((!p'.
             complexity p' < 1
             ==> (!b.
                      sigmapi b 1 p' /\ FV p' = {}
                      ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                          (~b /\ ~holds v p'
                           ==> {robinson} |-- p' --> False)))
        ==> (!b.
                 FV True = {}
                 ==> (b /\ holds v True ==> {robinson} |-- True) /\
                     (~b /\ ~holds v True
                      ==> {robinson} |-- True --> False)))) /\
      ((!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 === a1) = {}
                     ==> (b /\ holds v (a0 === a1)
                          ==> {robinson} |-- a0 === a1) /\
                         (~b /\ ~holds v (a0 === a1)
                          ==> {robinson} |-- a0 === a1 --> False))) /\
       (!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 << a1) = {}
                     ==> (b /\ holds v (a0 << a1)
                          ==> {robinson} |-- a0 << a1) /\
                         (~b /\ ~holds v (a0 << a1)
                          ==> {robinson} |-- a0 << a1 --> False))) /\
       (!a0 a1.
            (!p'.
                 complexity p' < 1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     FV (a0 <<= a1) = {}
                     ==> (b /\ holds v (a0 <<= a1)
                          ==> {robinson} |-- a0 <<= a1) /\
                         (~b /\ ~holds v (a0 <<= a1)
                          ==> {robinson} |-- a0 <<= a1 --> False)))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi (~b) 1 a /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      ((!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 6
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 && a1) = {}
                     ==> (b /\ holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1) /\
                         (~b /\ ~holds v (a0 && a1)
                          ==> {robinson} |-- a0 && a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 16
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 || a1) = {}
                     ==> (b /\ holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1) /\
                         (~b /\ ~holds v (a0 || a1)
                          ==> {robinson} |-- a0 || a1 --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' < complexity a0 + complexity a1 + 1
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                     FV (a0 --> a1) = {}
                     ==> (b /\ holds v (a0 --> a1)
                          ==> {robinson} |-- a0 --> a1) /\
                         (~b /\ ~holds v (a0 --> a1)
                          ==> {robinson} |-- (a0 --> a1) --> False))) /\
       (!a0 a1.
            ((!p'.
                  complexity p' < complexity a0
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a0 /\ FV a0 = {}
                      ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                          (~b /\ ~holds v a0
                           ==> {robinson} |-- a0 --> False))) /\
            ((!p'.
                  complexity p' < complexity a1
                  ==> (!b.
                           sigmapi b 1 p' /\ FV p' = {}
                           ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                               (~b /\ ~holds v p'
                                ==> {robinson} |-- p' --> False)))
             ==> (!b.
                      sigmapi b 1 a1 /\ FV a1 = {}
                      ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                          (~b /\ ~holds v a1
                           ==> {robinson} |-- a1 --> False)))
            ==> (!p'.
                     complexity p' <
                     2 * (complexity a0 + complexity a1) + 9
                     ==> (!b.
                              sigmapi b 1 p' /\ FV p' = {}
                              ==> (b /\ holds v p'
                                   ==> {robinson} |-- p') /\
                                  (~b /\ ~holds v p'
                                   ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                      sigmapi b 1 a1 /\
                      sigmapi (~b) 1 a1) /\
                     FV (a0 <-> a1) = {}
                     ==> (b /\ holds v (a0 <-> a1)
                          ==> {robinson} |-- a0 <-> a1) /\
                         (~b /\ ~holds v (a0 <-> a1)
                          ==> {robinson} |-- (a0 <-> a1) --> False)))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [487]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,486;
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV False = {}
                ==> (b /\ holds v False ==> {robinson} |-- False) /\
                    (~b /\ ~holds v False
                     ==> {robinson} |-- False --> False))) /\
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV True = {}
                ==> (b /\ holds v True ==> {robinson} |-- True) /\
                    (~b /\ ~holds v True
                     ==> {robinson} |-- True --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 === a1) = {}
                    ==> (b /\ holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1) /\
                        (~b /\ ~holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 << a1) = {}
                    ==> (b /\ holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1) /\
                        (~b /\ ~holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 <<= a1) = {}
                    ==> (b /\ holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1) /\
                        (~b /\ ~holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1 --> False))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi (~b) 1 a /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 6
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 && a1) = {}
                    ==> (b /\ holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1) /\
                        (~b /\ ~holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 16
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 || a1) = {}
                    ==> (b /\ holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1) /\
                        (~b /\ ~holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 --> a1) = {}
                    ==> (b /\ holds v (a0 --> a1)
                         ==> {robinson} |-- a0 --> a1) /\
                        (~b /\ ~holds v (a0 --> a1)
                         ==> {robinson} |-- (a0 --> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' <
                    2 * (complexity a0 + complexity a1) + 9
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                     sigmapi b 1 a1 /\
                     sigmapi (~b) 1 a1) /\
                    FV (a0 <-> a1) = {}
                    ==> (b /\ holds v (a0 <-> a1)
                         ==> {robinson} |-- a0 <-> a1) /\
                        (~b /\ ~holds v (a0 <-> a1)
                         ==> {robinson} |-- (a0 <-> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((~b \/
                      (?q t.
                           (a1 = V a0 << t --> q \/
                            a1 = V a0 <<= t --> q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((b \/
                      (?q t.
                           (a1 = V a0 << t && q \/
                            a1 = V a0 <<= t && q) /\
                           ~(a0 IN FVT t))) /\
                     sigmapi b 1 a1) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [488]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term
        "a /\\ b /\\ c /\\ d /\\ e /\\ f /\\ g /\\ h /\\ i /\\ j /\\ k /\\ l <=>\n       (a /\\ b) /\\ (c /\\ d /\\ e) /\\ f /\\ (g /\\ h /\\ i /\\ j) /\\ (k /\\ l)")]),487;
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV False = {}
                ==> (b /\ holds v False ==> {robinson} |-- False) /\
                    (~b /\ ~holds v False
                     ==> {robinson} |-- False --> False))) /\
      ((!p'.
            complexity p' < 1
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                FV True = {}
                ==> (b /\ holds v True ==> {robinson} |-- True) /\
                    (~b /\ ~holds v True
                     ==> {robinson} |-- True --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 === a1) = {}
                    ==> (b /\ holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1) /\
                        (~b /\ ~holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 << a1) = {}
                    ==> (b /\ holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1) /\
                        (~b /\ ~holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    FV (a0 <<= a1) = {}
                    ==> (b /\ holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1) /\
                        (~b /\ ~holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1 --> False))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi (~b) 1 a /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 6
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 && a1) = {}
                    ==> (b /\ holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1) /\
                        (~b /\ ~holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 16
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi b 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 || a1) = {}
                    ==> (b /\ holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1) /\
                        (~b /\ ~holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (sigmapi (~b) 1 a0 /\ sigmapi b 1 a1) /\
                    FV (a0 --> a1) = {}
                    ==> (b /\ holds v (a0 --> a1)
                         ==> {robinson} |-- a0 --> a1) /\
                        (~b /\ ~holds v (a0 --> a1)
                         ==> {robinson} |-- (a0 --> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' <
                    2 * (complexity a0 + complexity a1) + 9
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    ((sigmapi b 1 a0 /\ sigmapi (~b) 1 a0) /\
                     sigmapi b 1 a1 /\
                     sigmapi (~b) 1 a1) /\
                    FV (a0 <-> a1) = {}
                    ==> (b /\ holds v (a0 <-> a1)
                         ==> {robinson} |-- a0 <-> a1) /\
                        (~b /\ ~holds v (a0 <-> a1)
                         ==> {robinson} |-- (a0 <-> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (if ~b \/
                        (?q t.
                             (a1 = V a0 << t --> q \/
                              a1 = V a0 <<= t --> q) /\
                             ~(a0 IN FVT t))
                     then sigmapi b 1 a1
                     else F) /\
                    FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    (if b \/
                        (?q t.
                             (a1 = V a0 << t && q \/
                              a1 = V a0 <<= t && q) /\
                             ~(a0 IN FVT t))
                     then sigmapi b 1 a1
                     else F) /\
                    FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [489]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "(if p then q else F) <=> p /\\ q")]),488;
      ((!p'.
            complexity p' < complexity False
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                sigmapi b 1 False /\ FV False = {}
                ==> (b /\ holds v False ==> {robinson} |-- False) /\
                    (~b /\ ~holds v False
                     ==> {robinson} |-- False --> False))) /\
      ((!p'.
            complexity p' < complexity True
            ==> (!b.
                     sigmapi b 1 p' /\ FV p' = {}
                     ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                         (~b /\ ~holds v p'
                          ==> {robinson} |-- p' --> False)))
       ==> (!b.
                sigmapi b 1 True /\ FV True = {}
                ==> (b /\ holds v True ==> {robinson} |-- True) /\
                    (~b /\ ~holds v True
                     ==> {robinson} |-- True --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 === a1)
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 === a1) /\ FV (a0 === a1) = {}
                    ==> (b /\ holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1) /\
                        (~b /\ ~holds v (a0 === a1)
                         ==> {robinson} |-- a0 === a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 << a1)
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 << a1) /\ FV (a0 << a1) = {}
                    ==> (b /\ holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1) /\
                        (~b /\ ~holds v (a0 << a1)
                         ==> {robinson} |-- a0 << a1 --> False))) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 <<= a1)
                ==> (!b.
                         sigmapi b 1 p' /\ FV p' = {}
                         ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                             (~b /\ ~holds v p'
                              ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 <<= a1) /\ FV (a0 <<= a1) = {}
                    ==> (b /\ holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1) /\
                        (~b /\ ~holds v (a0 <<= a1)
                         ==> {robinson} |-- a0 <<= a1 --> False))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a /\ FV a = {}
                     ==> (b /\ holds v a ==> {robinson} |-- a) /\
                         (~b /\ ~holds v a
                          ==> {robinson} |-- a --> False)))
           ==> (!p'.
                    complexity p' < complexity (Not a)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (Not a) /\ FV (Not a) = {}
                    ==> (b /\ holds v (Not a) ==> {robinson} |-- Not a) /\
                        (~b /\ ~holds v (Not a)
                         ==> {robinson} |-- Not a --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (a0 && a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 && a1) /\ FV (a0 && a1) = {}
                    ==> (b /\ holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1) /\
                        (~b /\ ~holds v (a0 && a1)
                         ==> {robinson} |-- a0 && a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (a0 || a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 || a1) /\ FV (a0 || a1) = {}
                    ==> (b /\ holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1) /\
                        (~b /\ ~holds v (a0 || a1)
                         ==> {robinson} |-- a0 || a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (a0 --> a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 --> a1) /\ FV (a0 --> a1) = {}
                    ==> (b /\ holds v (a0 --> a1)
                         ==> {robinson} |-- a0 --> a1) /\
                        (~b /\ ~holds v (a0 --> a1)
                         ==> {robinson} |-- (a0 --> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a0 /\ FV a0 = {}
                     ==> (b /\ holds v a0 ==> {robinson} |-- a0) /\
                         (~b /\ ~holds v a0
                          ==> {robinson} |-- a0 --> False))) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (a0 <-> a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (a0 <-> a1) /\ FV (a0 <-> a1) = {}
                    ==> (b /\ holds v (a0 <-> a1)
                         ==> {robinson} |-- a0 <-> a1) /\
                        (~b /\ ~holds v (a0 <-> a1)
                         ==> {robinson} |-- (a0 <-> a1) --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (!! a0 a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (!! a0 a1) /\ FV (!! a0 a1) = {}
                    ==> (b /\ holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1) /\
                        (~b /\ ~holds v (!! a0 a1)
                         ==> {robinson} |-- !! a0 a1 --> False))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!b.
                          sigmapi b 1 p' /\ FV p' = {}
                          ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                              (~b /\ ~holds v p'
                               ==> {robinson} |-- p' --> False)))
            ==> (!b.
                     sigmapi b 1 a1 /\ FV a1 = {}
                     ==> (b /\ holds v a1 ==> {robinson} |-- a1) /\
                         (~b /\ ~holds v a1
                          ==> {robinson} |-- a1 --> False)))
           ==> (!p'.
                    complexity p' < complexity (?? a0 a1)
                    ==> (!b.
                             sigmapi b 1 p' /\ FV p' = {}
                             ==> (b /\ holds v p'
                                  ==> {robinson} |-- p') /\
                                 (~b /\ ~holds v p'
                                  ==> {robinson} |-- p' --> False)))
           ==> (!b.
                    sigmapi b 1 (?? a0 a1) /\ FV (?? a0 a1) = {}
                    ==> (b /\ holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1) /\
                        (~b /\ ~holds v (?? a0 a1)
                         ==> {robinson} |-- ?? a0 a1 --> False))) [490]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; complexity; ARITH]),489;
      !p.
          (!p'.
               complexity p' < complexity p
               ==> (!b.
                        sigmapi b 1 p' /\ FV p' = {}
                        ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                            (~b /\ ~holds v p'
                             ==> {robinson} |-- p' --> False)))
          ==> (!b.
                   sigmapi b 1 p /\ FV p = {}
                   ==> (b /\ holds v p ==> {robinson} |-- p) /\
                       (~b /\ ~holds v p
                        ==> {robinson} |-- p --> False)) [491]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),490;
      (!p'.
           complexity p' < complexity p
           ==> (!b.
                    sigmapi b 1 p' /\ FV p' = {}
                    ==> (b /\ holds v p' ==> {robinson} |-- p') /\
                        (~b /\ ~holds v p'
                         ==> {robinson} |-- p' --> False)))
      ==> (!b.
               sigmapi b 1 p /\ FV p = {}
               ==> (b /\ holds v p ==> {robinson} |-- p) /\
                   (~b /\ ~holds v p ==> {robinson} |-- p --> False)) [492]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),491;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,492;
    !b.
    sigmapi b 1 p /\ FV p = {}
    ==> (b /\ holds v p ==> {robinson} |-- p) /\
    (~b /\ ~holds v p ==> {robinson} |-- p --> False) [493]
      by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "complexity p")),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [closed]),493;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence a nice alternative form of Goedel's theorem for any consistent      *)
(* sigma_1-definable axioms A that extend (i.e. prove) the Robinson axioms.  *)
(* ------------------------------------------------------------------------- *)

let G1_ROBINSON = Miz3_inline.prove
 (`!A. definable_by (SIGMA 1) (IMAGE gform A) /\
       consistent A /\ A |-- robinson
       ==> ?G. PI 1 G /\
               closed G /\
               arithtrue G /\
               ~(A |-- G) /\
               (sound_for (SIGMA 1 INTER closed) A ==> ~(A |-- Not G))`,
  ("@binding:Arithmetic/sigmacomplete.ml:570:4:G1_ROBINSON:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((definable_by :(form->bool)->(num->bool)->bool)
        ((SIGMA :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((IMAGE :(form->num)->(form->bool)->num->bool)
         (gform :form->num)) (A :form->bool))))
     ((((/\) :bool->bool->bool)
       ((consistent :(form->bool)->bool) (A :form->bool)))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       (robinson :form)))))
   (((?) :(form->bool)->bool)
    (\(G :form).
     ((((/\) :bool->bool->bool)
       (((PI :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
      ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
       ((((/\) :bool->bool->bool) ((arithtrue :form->bool) (G :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (G :form))))
         ((((==>) :bool->bool->bool)
           (((sound_for :(form->bool)->(form->bool)->bool)
             ((((INTER) :(form->bool)->(form->bool)->form->bool)
               ((SIGMA :num->form->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (closed :form->bool))) (A :form->bool)))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((Not :form->form) (G :form)))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       (robinson :form)))
     ((((==>) :bool->bool->bool)
       ((consistent :(form->bool)->bool) (A :form->bool)))
      ((((==>) :bool->bool->bool)
        (((definable_by :(form->bool)->(num->bool)->bool)
          ((SIGMA :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((IMAGE :(form->num)->(form->bool)->num->bool)
           (gform :form->num)) (A :form->bool))))
       (((?) :(form->bool)->bool)
        (\(G :form).
         ((((/\) :bool->bool->bool)
           (((PI :num->form->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (G :form)))
          ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
           ((((/\) :bool->bool->bool)
             ((arithtrue :form->bool) (G :form)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (G :form))))
             ((((==>) :bool->bool->bool)
               (((sound_for :(form->bool)->(form->bool)->bool)
                 ((((INTER) :(form->bool)->(form->bool)->form->bool)
                   ((SIGMA :num->form->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (closed :form->bool))) (A :form->bool)))
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((Not :form->form) (G :form)))))))))))))))) [2]
  proof
    let A be form->bool;
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (robinson :form)) [3];
    assume (consistent:(form->bool)->bool) (A:form->bool) [4];
    assume (definable_by:(form->bool)->(num->bool)->bool)
           ((SIGMA:num->form->bool) 1)
           ((IMAGE:(form->num)->(form->bool)->num->bool)
            (gform:form->num)
           (A:form->bool)) [5];
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool) (p :form))
             ((SIGMA :num->form->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((IN) :form->(form->bool)->bool) (p :form))
            (closed :form->bool))))
         ((arithtrue :form->bool) (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))) [6]
    proof
      let p be form;
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))))
       ((((==>) :bool->bool->bool) ((closed :form->bool) (p :form)))
        ((((==>) :bool->bool->bool)
          (((SIGMA :num->form->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (p :form)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))) [7]
      proof
        assume !(v:num->num).
                   (holds:(num->num)->form->bool) (v:num->num) (p:form) [8];
        assume (closed:form->bool) (p:form) [9];
        assume (SIGMA:num->form->bool) 1 (p:form) [10];
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool))) (p :form)))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((closed :form->bool) (robinson :form)))
            ((((=) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
               ((((-->) :form->form->form) (robinson :form)) (p :form))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool))) (p :form)))))
          ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
           ((((-->) :form->form->form) (robinson :form)) (p :form))))) [11]
        proof
          assume ((((|--) :(form->bool)->form->bool)
                   ((((INSERT) :form->(form->bool)->form->bool)
                     (robinson :form)) (EMPTY :form->bool))) (p :form)) [12];
          (({0} UNION {1}) UNION {0} UNION {1}) DELETE 1 DELETE 0 UNION
          (({1} UNION {}) UNION ({1} UNION {0}) DELETE 0) DELETE 1 UNION
          (({} UNION {1}) UNION {1}) DELETE 1 UNION
          (({0} UNION {1}) UNION {0} UNION {1}) DELETE 1 DELETE 0 UNION
          (({} UNION {1}) UNION {}) DELETE 1 UNION
          (({0} UNION {1}) UNION {1} UNION {0} UNION {1}) DELETE
          1 DELETE
          0 UNION
          (({0} UNION {1}) UNION (({0} UNION {2}) UNION {1}) DELETE 2) DELETE
          1 DELETE
          0 UNION
          (({0} UNION {1}) UNION {0} UNION {1}) DELETE 1 DELETE 0 =
          {} [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SET_TAC []),5,4,3,10,9,8,12;
          (closed:form->bool) (robinson:form) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [robinson; closed; FV; FVT]),5,4,3,10,9,8,12,13;
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((closed :form->bool) (robinson :form)))
             ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
              ((((-->) :form->form->form) (robinson :form)) (p :form)))))
           ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
            ((((-->) :form->form->form) (robinson :form)) (p :form)))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,3,10,9,8,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,12,15;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (T :bool))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (p :form))) ((closed :form->bool) (p :form))))
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) (T :bool))
                (((holds :(num->num)->form->bool) (I :num->num))
                 (p :form))))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool))) (p :form))))
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) (((~) :bool->bool) (T :bool)))
               (((~) :bool->bool)
                (((holds :(num->num)->form->bool) (I :num->num))
                 (p :form)))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((-->) :form->form->form) (p :form)) (False :form)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((closed :form->bool) (robinson :form)))
            ((((=) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
               ((((-->) :form->form->form) (robinson :form)) (p :form))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool))) (p :form)))))
          ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
           ((((-->) :form->form->form) (robinson :form)) (p :form))))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM SIGMA]),5,4,3,10,9,8,11;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((closed :form->bool) (robinson :form)))
           ((((=) :bool->bool->bool)
             ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
              ((((-->) :form->form->form) (robinson :form)) (p :form))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool))) (p :form)))))
         ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
          ((((-->) :form->form->form) (robinson :form)) (p :form)))) [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "I:num->num"; parse_term "p:form"; parse_term "T"]
     SIGMAPI1_COMPLETE)),5,4,3,10,9,8,16;
        ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
         ((((-->) :form->form->form) (robinson :form)) (p :form))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) DEDUCTION)) snd)),5,4,3,10,9,8,17;
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (EMPTY :form->bool)) (A :form->bool)))
         ((((|--) :(form->bool)->form->bool) (EMPTY :form->bool))
          ((((-->) :form->form->form) (robinson :form)) (p :form)))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EMPTY_SUBSET]),5,4,3,10,9,8,18;
        (((?) :((form->bool)->bool)->bool)
         (\(A' :form->bool).
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (A' :form->bool)) (A :form->bool)))
           ((((|--) :(form->bool)->form->bool) (A' :form->bool))
            ((((-->) :form->form->form) (robinson :form)) (p :form)))))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:form->bool")),5,4,3,10,9,8,19;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (robinson :form)) (p :form))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROVES_MONO),5,4,3,10,9,8,20;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (robinson :form)) (p :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (robinson :form))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,21;
        (((?) :(form->bool)->bool)
         (\(p' :form).
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form) (p' :form)) (p :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p' :form))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "robinson")),5,4,3,10,9,8,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC modusponens),5,4,3,10,9,8,23;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((SIGMA :num->form->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (p :form))) ((closed :form->bool) (p :form))))
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((holds :(num->num)->form->bool) (v :num->num)) (p :form))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN; arithtrue]),5,4,3,24;
    (consistent:(form->bool)->bool) (A:form->bool) /\
    (complete_for:(form->bool)->(form->bool)->bool)
    ((SIGMA:num->form->bool) 1 INTER (closed:form->bool))
    (A:form->bool) /\
    (definable_by:(form->bool)->(num->bool)->bool)
    ((SIGMA:num->form->bool) 1)
    ((IMAGE:(form->num)->(form->bool)->num->bool) (gform:form->num)
    (A:form->bool)) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [complete_for; INTER; IN_ELIM_THM]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC G1_TRAD),5,4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More metaproperties of axioms systems now we have some derived rules.     *)
(* ------------------------------------------------------------------------- *)

let complete = new_definition
  `complete A <=> !p. closed p ==> A |-- p \/ A |-- Not p`;;

let sound = new_definition
  `sound A <=> !p. A |-- p ==> arithtrue p`;;

let semcomplete = new_definition
  `semcomplete A <=> !p. arithtrue p ==> A |-- p`;;

let generalize = new_definition
  `generalize vs p = ITLIST (!!) vs p`;;

let closure = new_definition
  `closure p = generalize (list_of_set(FV p)) p`;;

let TRUE_GENERALIZE = Miz3_inline.prove
 (`!vs p. arithtrue(generalize vs p) <=> arithtrue p`,
  ("@binding:Arithmetic/sigmacomplete.ml:609:4:TRUE_GENERALIZE:0", {miz|!(vs:(num)list) (p:form).
    (arithtrue:form->bool)
    ((generalize:(num)list->form->form) (vs:(num)list) (p:form)) =
    (arithtrue:form->bool) (p:form) [1]
proof
  !(p:form).
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            []
           (p:form))) =
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form)) [2]
    by REWRITE_TAC [ITLIST; holds];
  !(h:num) (t:(num)list).
      (!(p:form).
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num)
                ((ITLIST:(num->form->form)->(num)list->form->form)
                 (!! :num->form->form)
                 (t:(num)list)
                (p:form))) =
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form)))
      ==> (!(p:form).
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    ((ITLIST:(num->form->form)->(num)list->form->form)
                     (!! :num->form->form)
                     ((CONS:num->(num)list->(num)list) (h:num)
                     (t:(num)list))
                    (p:form))) =
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    (p:form))) [3]
  proof
    let h be num;
    let t be (num)list;
    assume !(p:form).
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    ((ITLIST:(num->form->form)->(num)list->form->form)
                     (!! :num->form->form)
                     (t:(num)list)
                    (p:form))) =
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    (p:form)) [4];
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((=) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(num->bool)->bool)
           (\(a :num).
            (((holds :(num->num)->form->bool)
              (((((|->) :num->num->(num->num)->num->num) (h :num))
                (a :num)) (v :num->num)))
             ((((ITLIST :(num->form->form)->(num)list->form->form)
                (!! :num->form->form)) (t :(num)list)) (p :form))))))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         (((holds :(num->num)->form->bool) (v :num->num)) (p :form))))))) [5]
    proof
      let p be form;
      ((((=) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(num->bool)->bool)
           (\(a :num).
            (((holds :(num->num)->form->bool)
              (((((|->) :num->num->(num->num)->num->num) (h :num))
                (a :num)) (v :num->num)))
             ((((ITLIST :(num->form->form)->(num)list->form->form)
                (!! :num->form->form)) (t :(num)list)) (p :form))))))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         (((holds :(num->num)->form->bool) (v :num->num))
          ((((ITLIST :(num->form->form)->(num)list->form->form)
             (!! :num->form->form)) (t :(num)list)) (p :form)))))) [6]
        from MESON_TAC [VALMOD_REPEAT];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])),4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; holds]),4,5;
  !(vs:(num)list) (p:form).
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (vs:(num)list)
           (p:form))) =
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [generalize; arithtrue]),7;
|miz}));;

let PROVABLE_GENERALIZE = Miz3_inline.prove
 (`!A p vs. A |-- generalize vs p <=> A |-- p`,
  ("@binding:Arithmetic/sigmacomplete.ml:616:4:PROVABLE_GENERALIZE:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :((num)list->bool)->bool)
     (\(vs :(num)list).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         (((generalize :(num)list->form->form) (vs :(num)list))
          (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))))) [1]
proof
  let A be form->bool;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :((num)list->bool)->bool)
     (\(vs :(num)list).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         (((generalize :(num)list->form->form) (vs :(num)list))
          (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))) [2]
  proof
    let p be form;
    ((((=) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((ITLIST :(num->form->form)->(num)list->form->form)
          (!! :num->form->form)) (NIL :(num)list)) (p :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [3]
      by REWRITE_TAC [ITLIST];
    (((!) :(num->bool)->bool)
     (\(h :num).
      (((!) :((num)list->bool)->bool)
       (\(t :(num)list).
        ((((==>) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((ITLIST :(num->form->form)->(num)list->form->form)
                (!! :num->form->form)) (t :(num)list)) (p :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p :form))))
         ((((=) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((ITLIST :(num->form->form)->(num)list->form->form)
               (!! :num->form->form))
              (((CONS :num->(num)list->(num)list) (h :num))
               (t :(num)list))) (p :form))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form)))))))) [4]
    proof
      let h be num;
      let t be (num)list;
      assume ((((=) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((ITLIST :(num->form->form)->(num)list->form->form)
                   (!! :num->form->form)) (t :(num)list)) (p :form))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (p :form))) [5];
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         (((!! :num->form->form) (h :num))
          ((((ITLIST :(num->form->form)->(num)list->form->form)
             (!! :num->form->form)) (t :(num)list)) (p :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((ITLIST :(num->form->form)->(num)list->form->form)
           (!! :num->form->form)) (t :(num)list)) (p :form)))) [6]
        from MESON_TAC [spec; gen; FORMSUBST_TRIV; ASSIGN_TRIV];
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         (((!! :num->form->form) (h :num))
          ((((ITLIST :(num->form->form)->(num)list->form->form)
             (!! :num->form->form)) (t :(num)list)) (p :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST]),5,7;
    (((!) :((num)list->bool)->bool)
     (\(vs :(num)list).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((ITLIST :(num->form->form)->(num)list->form->form)
            (!! :num->form->form)) (vs :(num)list)) (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [generalize]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let FV_GENERALIZE = Miz3_inline.prove
 (`!p vs. FV(generalize vs p) = FV(p) DIFF (set_of_list vs)`,
  ("@binding:Arithmetic/sigmacomplete.ml:622:4:FV_GENERALIZE:0", {miz|!(p:form) (vs:(num)list).
    (FV:form->num->bool)
    ((generalize:(num)list->form->form) (vs:(num)list) (p:form)) =
    (FV:form->num->bool) (p:form) DIFF
    (set_of_list:(num)list->num->bool) (vs:(num)list) [1]
proof
  let p be form;
  (FV:form->num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   []
  (p:form)) =
  (FV:form->num->bool) (p:form) DIFF
  (set_of_list:(num)list->num->bool) [] [2]
    by REWRITE_TAC [set_of_list; DIFF_EMPTY; ITLIST];
  !(h:num) (t:(num)list).
      (FV:form->num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (t:(num)list)
      (p:form)) =
      (FV:form->num->bool) (p:form) DIFF
      (set_of_list:(num)list->num->bool) (t:(num)list)
      ==> (FV:form->num->bool)
          ((ITLIST:(num->form->form)->(num)list->form->form)
           (!! :num->form->form)
           ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))
          (p:form)) =
          (FV:form->num->bool) (p:form) DIFF
          (set_of_list:(num)list->num->bool)
          ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list)) [3]
  proof
    let h be num;
    let t be (num)list;
    assume (FV:form->num->bool)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (t:(num)list)
           (p:form)) =
           (FV:form->num->bool) (p:form) DIFF
           (set_of_list:(num)list->num->bool) (t:(num)list) [4];
    ((FV:form->num->bool) (p:form) DIFF
     (set_of_list:(num)list->num->bool) (t:(num)list)) DELETE
    (h:num) =
    (FV:form->num->bool) (p:form) DIFF
    (h:num) INSERT (set_of_list:(num)list->num->bool) (t:(num)list) [5]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),4;
    (FV:form->num->bool)
    ((!! :num->form->form) (h:num)
    ((ITLIST:(num->form->form)->(num)list->form->form)
     (!! :num->form->form)
     (t:(num)list)
    (p:form))) =
    (FV:form->num->bool) (p:form) DIFF
    (h:num) INSERT (set_of_list:(num)list->num->bool) (t:(num)list) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FV]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [set_of_list; DIFF_EMPTY; ITLIST]),4,6;
  !(vs:(num)list).
      (FV:form->num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (vs:(num)list)
      (p:form)) =
      (FV:form->num->bool) (p:form) DIFF
      (set_of_list:(num)list->num->bool) (vs:(num)list) [7]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [generalize]),7;
|miz}));;

let CLOSED_CLOSURE = Miz3_inline.prove
 (`!p. closed(closure p)`,
  ("@binding:Arithmetic/sigmacomplete.ml:628:4:CLOSED_CLOSURE:0", {miz|!(p:form). (closed:form->bool) ((closure:form->form) (p:form)) [1]
proof
  !(p:form).
      (FV:form->num->bool) (p:form) DIFF
      (set_of_list:(num)list->num->bool)
      ((list_of_set:(num->bool)->(num)list)
      ((FV:form->num->bool) (p:form))) =
      {} [2] by SIMP_TAC [SET_OF_LIST_OF_SET; FV_FINITE; DIFF_EQ_EMPTY];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [closed; closure; FV_GENERALIZE]),2;
|miz}));;

let TRUE_CLOSURE = Miz3_inline.prove
 (`!p. arithtrue(closure p) <=> arithtrue p`,
  ("@binding:Arithmetic/sigmacomplete.ml:633:4:TRUE_CLOSURE:0", {miz|!(p:form).
    (arithtrue:form->bool) ((closure:form->form) (p:form)) =
    (arithtrue:form->bool) (p:form) [1] by REWRITE_TAC [closure; TRUE_GENERALIZE];
|miz}));;

let PROVABLE_CLOSURE = Miz3_inline.prove
 (`!A p. A |-- closure p <=> A |-- p`,
  ("@binding:Arithmetic/sigmacomplete.ml:637:4:PROVABLE_CLOSURE:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((=) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((closure :form->form) (p :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))) [1] by REWRITE_TAC [closure; PROVABLE_GENERALIZE];
|miz}));;

let DEFINABLE_DEFINABLE_BY = Miz3_inline.prove
 (`definable = definable_by (\x. T)`,
  ("@binding:Arithmetic/sigmacomplete.ml:641:4:DEFINABLE_DEFINABLE_BY:0", {miz|(definable:(num->bool)->bool) =
(definable_by:(form->bool)->(num->bool)->bool) (\(x:form). (T:bool)) [1] by REWRITE_TAC [FUN_EQ_THM; definable; definable_by];
|miz}));;

let DEFINABLE_ONEVAR = Miz3_inline.prove
 (`definable s <=> ?p x. (FV p = {x}) /\ !v. holds v p <=> (v x) IN s`,
  ("@binding:Arithmetic/sigmacomplete.ml:645:4:DEFINABLE_ONEVAR:0", {miz|parameter s be num->bool;
(definable:(num->bool)->bool) (s:num->bool) =
(?(p:form) (x:num).
     (FV:form->num->bool) (p:form) = {(x:num)} /\
     (!(v:num->num).
          (holds:(num->num)->form->bool) (v:num->num) (p:form) =
          ((v:num->num) (x:num) IN (s:num->bool)))) [1]
proof
  !(p:form) (x:num).
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form) =
           ((v:num->num) (x:num) IN (s:num->bool)))
      ==> (?(p:form) (x:num).
               (FV:form->num->bool) (p:form) = {(x:num)} /\
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    (p:form) =
                    ((v:num->num) (x:num) IN (s:num->bool)))) [2]
  proof
    let p be form;
    let x be num;
    assume !(v:num->num).
               (holds:(num->num)->form->bool) (v:num->num) (p:form) =
               ((v:num->num) (x:num) IN (s:num->bool)) [3];
    !(x':num).
        ((x':num) = (x:num) \/
         (?(y:num).
              (y:num) IN (FV:form->num->bool) (p:form) /\
              (~((y:num) = (x:num)) \/ (x':num) = (x:num)) /\
              (y:num) = (x:num))) =
        (x':num) =
        (x:num) [4] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    ((FVT:term->num->bool) ((V:num->term) (x:num)) UNION
     (FVT:term->num->bool) ((V:num->term) (x:num))) UNION
    {(x':num) | ?(y:num).
                    (y:num) IN (FV:form->num->bool) (p:form) /\
                    (x':num) IN
                    (FVT:term->num->bool)
                    (if (y:num) = (x:num)
                     then (V:num->term) (x:num)
                     else (Z:term))} =
    {(x:num)} /\
    (!(v:num->num).
         (((termval:(num->num)->term->num) (v:num->num) o
           (\(y:num).
                if (y:num) = (x:num)
                then (V:num->term) (x:num)
                else (Z:term)))
          (x:num) IN
          (s:num->bool)) =
         ((v:num->num) (x:num) IN (s:num->bool))) [5] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [COND_RAND;
  EXTENSION;
  IN_ELIM_THM;
  IN_SING;
  FVT;
  IN_UNION;
  COND_EXPAND;
  NOT_IN_EMPTY;
  o_THM;
  termval]),3,4;
    ((((/\) :bool->bool->bool)
    ((((=) :(num->bool)->(num->bool)->bool)
      ((FV :form->num->bool)
       ((((&&) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (x :num))))
        (((formsubst :(num->term)->form->form)
          (\(y :num).
           ((((COND :bool->term->term->term)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
     ((((INSERT) :num->(num->bool)->num->bool) (x :num))
      (EMPTY :num->bool))))
    (((!) :((num->num)->bool)->bool)
    (\(v :num->num).
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool) (v :num->num))
        ((((&&) :form->form->form)
          ((((===) :term->term->form) ((V :num->term) (x :num)))
           ((V :num->term) (x :num))))
         (((formsubst :(num->term)->form->form)
           (\(y :num).
            ((((COND :bool->term->term->term)
               ((((=) :num->num->bool) (y :num)) (x :num)))
              ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
      ((((IN) :num->(num->bool)->bool) ((v :num->num) (x :num)))
       (s :num->bool)))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HOLDS_FORMSUBST; FORMSUBST_FV; FV; holds]),3,5;
    (((?) :(num->bool)->bool)
     (\(x' :num).
      ((((/\) :bool->bool->bool)
        ((((=) :(num->bool)->(num->bool)->bool)
          ((FV :form->num->bool)
           ((((&&) :form->form->form)
             ((((===) :term->term->form) ((V :num->term) (x :num)))
              ((V :num->term) (x :num))))
            (((formsubst :(num->term)->form->form)
              (\(y :num).
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (y :num)) (x :num)))
                 ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
         ((((INSERT) :num->(num->bool)->num->bool) (x' :num))
          (EMPTY :num->bool))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v :num->num))
            ((((&&) :form->form->form)
              ((((===) :term->term->form) ((V :num->term) (x :num)))
               ((V :num->term) (x :num))))
             (((formsubst :(num->term)->form->form)
               (\(y :num).
                ((((COND :bool->term->term->term)
                   ((((=) :num->num->bool) (y :num)) (x :num)))
                  ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
          ((((IN) :num->(num->bool)->bool) ((v :num->num) (x' :num)))
           (s :num->bool)))))))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x:num")),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "(V x === V x) && formsubst (\\y. if y = x then V x else Z) p")),3,7;
  (?(p:form) (x:num).
       !(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form) =
           ((v:num->num) (x:num) IN (s:num->bool)))
  ==> (?(p:form) (x:num).
           (FV:form->num->bool) (p:form) = {(x:num)} /\
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form) =
                ((v:num->num) (x:num) IN (s:num->bool)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "p:form") (X_CHOOSE_TAC (parse_term "x:num")))),2;
  (?(p:form) (x:num).
       (FV:form->num->bool) (p:form) = {(x:num)} /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool))))
  ==> (?(p:form) (x:num).
           !(v:num->num).
               (holds:(num->num)->form->bool) (v:num->num) (p:form) =
               ((v:num->num) (x:num) IN (s:num->bool))) [9]
    from MESON_TAC [];
  (?(p:form) (x:num).
       !(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form) =
           ((v:num->num) (x:num) IN (s:num->bool))) =
  (?(p:form) (x:num).
       (FV:form->num->bool) (p:form) = {(x:num)} /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool)))) [10]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [definable]),10;
|miz}));;

let CLOSED_TRUE_OR_FALSE = Miz3_inline.prove
 (`!p. closed p ==> arithtrue p \/ arithtrue(Not p)`,
  ("@binding:Arithmetic/sigmacomplete.ml:656:4:CLOSED_TRUE_OR_FALSE:0", {miz|!(p:form).
    (closed:form->bool) (p:form)
    ==> (arithtrue:form->bool) (p:form) \/
        (arithtrue:form->bool) ((Not:form->form) (p:form)) [1]
proof
  !(p:form).
      (FV:form->num->bool) (p:form) = {}
      ==> (!(v:num->num).
               (holds:(num->num)->form->bool) (v:num->num) (p:form)) \/
          (!(v:num->num).
               ~(holds:(num->num)->form->bool) (v:num->num) (p:form)) [2]
  proof
    let p be form;
    assume (FV:form->num->bool) (p:form) = {} [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [closed; arithtrue; holds]),2;
|miz}));;

let SEMCOMPLETE_IMP_COMPLETE = Miz3_inline.prove
 (`!A. semcomplete A ==> complete A`,
  ("@binding:Arithmetic/sigmacomplete.ml:661:4:SEMCOMPLETE_IMP_COMPLETE:0", {miz|!(A:form->bool).
    (semcomplete:(form->bool)->bool) (A:form->bool)
    ==> (complete:(form->bool)->bool) (A:form->bool) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((arithtrue :form->bool) (p :form)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))))
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool) ((closed :form->bool) (p :form)))
        ((((\/) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (p :form)))))))))) [2]
    by MESON_TAC [CLOSED_TRUE_OR_FALSE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [semcomplete; complete]),2;
|miz}));;

let SOUND_CLOSED = Miz3_inline.prove
 (`sound A <=> !p. closed p /\ A |-- p ==> arithtrue p`,
  ("@binding:Arithmetic/sigmacomplete.ml:665:4:SOUND_CLOSED:0", {miz|parameter A be form->bool;
((((=) :bool->bool->bool)
  ((sound :(form->bool)->bool) (A :form->bool)))
 (((!) :(form->bool)->bool)
  (\(p :form).
   ((((==>) :bool->bool->bool)
     ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
      ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
    ((arithtrue :form->bool) (p :form)))))) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((arithtrue :form->bool) (p :form))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
      ((arithtrue :form->bool) (p :form)))))) [2] by MESON_TAC [];
  ((((==>) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))) ((arithtrue :form->bool) (p :form))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
      ((arithtrue :form->bool) (p :form)))))) [3]
    from MESON_TAC [TRUE_CLOSURE; PROVABLE_CLOSURE; CLOSED_CLOSURE];
  ((((=) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((arithtrue :form->bool) (p :form))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
      ((arithtrue :form->bool) (p :form)))))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sound]),4;
|miz}));;

let SOUND_IMP_CONSISTENT = Miz3_inline.prove
 (`!A. sound A ==> consistent A`,
  ("@binding:Arithmetic/sigmacomplete.ml:670:4:SOUND_IMP_CONSISTENT:0", {miz|!(A:form->bool).
    (sound:(form->bool)->bool) (A:form->bool)
    ==> (consistent:(form->bool)->bool) (A:form->bool) [1]
proof
  ~(arithtrue:form->bool) (False:form) [2]
    by REWRITE_TAC [arithtrue; holds];
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form))) ((arithtrue :form->bool) (p :form))))))
     (((~) :bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       (False :form)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "~(arithtrue False)") (fun th -> MESON_TAC [th])),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sound; consistent; CONSISTENT_ALT]),3;
|miz}));;

let SEMCOMPLETE_SOUND_EQ_CONSISTENT = Miz3_inline.prove
 (`!A. semcomplete A ==> (sound A <=> consistent A)`,
  ("@binding:Arithmetic/sigmacomplete.ml:676:4:SEMCOMPLETE_SOUND_EQ_CONSISTENT:0", {miz|!(A:form->bool).
    (semcomplete:(form->bool)->bool) (A:form->bool)
    ==> (sound:(form->bool)->bool) (A:form->bool) =
        (consistent:(form->bool)->bool) (A:form->bool) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((arithtrue :form->bool) (p :form)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))))
     ((((=) :bool->bool->bool)
       ((sound :(form->bool)->bool) (A :form->bool)))
      ((consistent :(form->bool)->bool) (A :form->bool)))))) [2]
  proof
    let A be form->bool;
    assume (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((arithtrue :form->bool) (p :form)))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (p :form))))) [3];
    (sound:(form->bool)->bool) (A:form->bool)
    ==> (consistent:(form->bool)->bool) (A:form->bool) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SOUND_IMP_CONSISTENT]),3;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((/\) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p :form)))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (p :form))))))))
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form)))) ((arithtrue :form->bool) (p :form)))))) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [CLOSED_TRUE_OR_FALSE]),3;
    (consistent:(form->bool)->bool) (A:form->bool)
    ==> (sound:(form->bool)->bool) (A:form->bool) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [consistent; SOUND_CLOSED]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [semcomplete]),2;
|miz}));;

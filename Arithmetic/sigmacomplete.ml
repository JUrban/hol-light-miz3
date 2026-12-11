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
  ("@binding:Arithmetic/sigmacomplete.ml:96:4:SIGMA1_COMPLETE_TERM:0", {miz|(((!) :((num->num)->bool)->bool)
 (\(v :num->num).
  (((!) :(term->bool)->bool)
   (\(t :term).
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (t :term))) (EMPTY :num->bool)))
         ((((=) :num->num->bool)
           (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
          (n :num))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) (t :term))
         ((numeral :num->term) (n :num))))))))))) [1]
proof
  let v be num->num;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       (n :num)))
     ((((|--) :(form->bool)->form->bool)
       ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
      ((((===) :term->term->form) (Z :term))
       ((numeral :num->term) (n :num))))))) [2]
  proof
    let n be num;
    ((((|--) :(form->bool)->form->bool)
    ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
    (EMPTY :form->bool))) ((((===) :term->term->form) (Z :term)) (Z :term))) [3]
      by MESON_TAC [axiom_eqrefl; add_assum];
    ((((|--) :(form->bool)->form->bool)
      ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
       (EMPTY :form->bool)))
     ((((===) :term->term->form) (Z :term))
      ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [numeral]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4;
  (((!) :(term->bool)->bool)
   (\(a :term).
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((=) :(num->bool)->(num->bool)->bool)
          ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) (a :term))
         ((numeral :num->term)
          (((termval :(num->num)->term->num) (v :num->num)) (a :term)))))))
     ((((==>) :bool->bool->bool)
       ((((=) :(num->bool)->(num->bool)->bool)
         ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form) ((Suc :term->term) (a :term)))
        ((numeral :num->term)
         ((SUC :num->num)
          (((termval :(num->num)->term->num) (v :num->num)) (a :term)))))))))) [5]
  proof
    let a be term;
    ((((==>) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
     ((((==>) :bool->bool->bool)
       ((((==>) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form) (a :term))
          ((numeral :num->term)
           (((termval :(num->num)->term->num) (v :num->num)) (a :term)))))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form) ((Suc :term->term) (a :term)))
        ((numeral :num->term)
         ((SUC :num->num)
          (((termval :(num->num)->term->num) (v :num->num)) (a :term)))))))) [6]
    proof
      assume (FVT:term->num->bool) (a:term) = {} [7];
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form) (a :term))
          ((numeral :num->term)
           (((termval :(num->num)->term->num) (v :num->num)) (a :term))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) ((Suc :term->term) (a :term)))
         ((Suc :term->term)
          ((numeral :num->term)
           (((termval :(num->num)->term->num) (v :num->num)) (a :term))))))) [8] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [SIGMA1_COMPLETE_ADD;
  SIGMA1_COMPLETE_MUL;
  cong_suc;
  cong_add;
  cong_mul;
  eq_trans_rule]),7;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((===) :term->term->form) (a :term))
           ((numeral :num->term)
            (((termval :(num->num)->term->num) (v :num->num))
             (a :term)))))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) ((Suc :term->term) (a :term)))
         ((numeral :num->term)
          ((SUC :num->num)
           (((termval :(num->num)->term->num) (v :num->num)) (a :term))))))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [numeral]),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EMPTY_UNION])),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th))),6;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) (a0 :term))
             ((numeral :num->term)
              (((termval :(num->num)->term->num) (v :num->num))
               (a0 :term)))))))
         ((((==>) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) (a1 :term))
            ((numeral :num->term)
             (((termval :(num->num)->term->num) (v :num->num))
              (a1 :term))))))))
       ((((==>) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             ((FVT :term->num->bool) (a0 :term)))
            ((FVT :term->num->bool) (a1 :term)))) (EMPTY :num->bool)))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((++) :term->term->term) (a0 :term)) (a1 :term)))
          ((numeral :num->term)
           ((((+) :num->num->num)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term)))))))))))) [10]
  proof
    let a0 a1 be term;
    ((((==>) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((FVT :term->num->bool) (a0 :term)))
         ((FVT :term->num->bool) (a1 :term)))) (EMPTY :num->bool)))
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) (a0 :term))
            ((numeral :num->term)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))))))
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((===) :term->term->form) (a1 :term))
           ((numeral :num->term)
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term))))))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((++) :term->term->term) (a0 :term)) (a1 :term)))
        ((numeral :num->term)
         ((((+) :num->num->num)
           (((termval :(num->num)->term->num) (v :num->num))
            (a0 :term)))
          (((termval :(num->num)->term->num) (v :num->num)) (a1 :term)))))))) [11]
    proof
      assume (FVT:term->num->bool) (a0:term) UNION
             (FVT:term->num->bool) (a1:term) =
             {} [12];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form) (a0 :term))
              ((numeral :num->term)
               (((termval :(num->num)->term->num) (v :num->num))
                (a0 :term)))))))
          ((((==>) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) (a1 :term))
             ((numeral :num->term)
              (((termval :(num->num)->term->num) (v :num->num))
               (a1 :term))))))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((++) :term->term->term) (a0 :term)) (a1 :term)))
          ((numeral :num->term)
           ((((+) :num->num->num)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term)))))))) [13]
      proof
        assume (FVT:term->num->bool) (a0:term) = {} /\
               (FVT:term->num->bool) (a1:term) = {} [14];
        ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
        ((((===) :term->term->form) (a0 :term))
        ((numeral :num->term)
         (((termval :(num->num)->term->num) (v :num->num)) (a0 :term))))))
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
        ((((===) :term->term->form) (a1 :term))
        ((numeral :num->term)
        (((termval :(num->num)->term->num) (v :num->num)) (a1 :term)))))))
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
        ((((===) :term->term->form)
        ((((++) :term->term->term) (a0 :term)) (a1 :term)))
        ((numeral :num->term)
        ((((+) :num->num->num)
        (((termval :(num->num)->term->num) (v :num->num)) (a0 :term)))
        (((termval :(num->num)->term->num) (v :num->num)) (a1 :term))))))) [15] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [SIGMA1_COMPLETE_ADD;
  SIGMA1_COMPLETE_MUL;
  cong_suc;
  cong_add;
  cong_mul;
  eq_trans_rule]),14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [numeral]),14,15;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EMPTY_UNION])),12,13;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th))),11;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) (a0 :term))
             ((numeral :num->term)
              (((termval :(num->num)->term->num) (v :num->num))
               (a0 :term)))))))
         ((((==>) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) (a1 :term))
            ((numeral :num->term)
             (((termval :(num->num)->term->num) (v :num->num))
              (a1 :term))))))))
       ((((==>) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             ((FVT :term->num->bool) (a0 :term)))
            ((FVT :term->num->bool) (a1 :term)))) (EMPTY :num->bool)))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((**) :term->term->term) (a0 :term)) (a1 :term)))
          ((numeral :num->term)
           ((((*) :num->num->num)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term)))))))))))) [16]
  proof
    let a0 a1 be term;
    ((((==>) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((FVT :term->num->bool) (a0 :term)))
         ((FVT :term->num->bool) (a1 :term)))) (EMPTY :num->bool)))
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) (a0 :term))
            ((numeral :num->term)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))))))
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((===) :term->term->form) (a1 :term))
           ((numeral :num->term)
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term))))))))
      ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
       ((((===) :term->term->form)
         ((((**) :term->term->term) (a0 :term)) (a1 :term)))
        ((numeral :num->term)
         ((((*) :num->num->num)
           (((termval :(num->num)->term->num) (v :num->num))
            (a0 :term)))
          (((termval :(num->num)->term->num) (v :num->num)) (a1 :term)))))))) [17]
    proof
      assume (FVT:term->num->bool) (a0:term) UNION
             (FVT:term->num->bool) (a1:term) =
             {} [18];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FVT :term->num->bool) (a0 :term))) (EMPTY :num->bool)))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form) (a0 :term))
              ((numeral :num->term)
               (((termval :(num->num)->term->num) (v :num->num))
                (a0 :term)))))))
          ((((==>) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) (a1 :term))
             ((numeral :num->term)
              (((termval :(num->num)->term->num) (v :num->num))
               (a1 :term))))))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form)
           ((((**) :term->term->term) (a0 :term)) (a1 :term)))
          ((numeral :num->term)
           ((((*) :num->num->num)
             (((termval :(num->num)->term->num) (v :num->num))
              (a0 :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (a1 :term)))))))) [19]
      proof
        assume (FVT:term->num->bool) (a0:term) = {} /\
               (FVT:term->num->bool) (a1:term) = {} [20];
        ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
         (EMPTY :form->bool)))
        ((((===) :term->term->form) (a0 :term))
        ((numeral :num->term)
         (((termval :(num->num)->term->num) (v :num->num)) (a0 :term))))))
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
        ((((===) :term->term->form) (a1 :term))
        ((numeral :num->term)
        (((termval :(num->num)->term->num) (v :num->num)) (a1 :term)))))))
        ((((|--) :(form->bool)->form->bool)
        ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
        (EMPTY :form->bool)))
        ((((===) :term->term->form)
        ((((**) :term->term->term) (a0 :term)) (a1 :term)))
        ((numeral :num->term)
        ((((*) :num->num->num)
        (((termval :(num->num)->term->num) (v :num->num)) (a0 :term)))
        (((termval :(num->num)->term->num) (v :num->num)) (a1 :term))))))) [21] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [SIGMA1_COMPLETE_ADD;
  SIGMA1_COMPLETE_MUL;
  cong_suc;
  cong_add;
  cong_mul;
  eq_trans_rule]),20;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [numeral]),20,21;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EMPTY_UNION])),18,19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th))),17;
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a :term).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (robinson :form)) (EMPTY :form->bool)))
          ((((===) :term->term->form) (a :term))
           ((numeral :num->term)
            (((termval :(num->num)->term->num) (v :num->num))
             (a :term)))))))
       ((((==>) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (robinson :form)) (EMPTY :form->bool)))
         ((((===) :term->term->form) ((Suc :term->term) (a :term)))
          ((numeral :num->term)
           ((SUC :num->num)
            (((termval :(num->num)->term->num) (v :num->num))
             (a :term)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               ((((=) :(num->bool)->(num->bool)->bool)
                 ((FVT :term->num->bool) (a0 :term)))
                (EMPTY :num->bool)))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((===) :term->term->form) (a0 :term))
                ((numeral :num->term)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a0 :term)))))))
            ((((==>) :bool->bool->bool)
              ((((=) :(num->bool)->(num->bool)->bool)
                ((FVT :term->num->bool) (a1 :term)))
               (EMPTY :num->bool)))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form) (a1 :term))
               ((numeral :num->term)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a1 :term))))))))
          ((((==>) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((FVT :term->num->bool) (a0 :term)))
               ((FVT :term->num->bool) (a1 :term))))
             (EMPTY :num->bool)))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form)
              ((((++) :term->term->term) (a0 :term)) (a1 :term)))
             ((numeral :num->term)
              ((((+) :num->num->num)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a0 :term)))
               (((termval :(num->num)->term->num) (v :num->num))
                (a1 :term)))))))))))))
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((=) :(num->bool)->(num->bool)->bool)
                ((FVT :term->num->bool) (a0 :term)))
               (EMPTY :num->bool)))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form) (a0 :term))
               ((numeral :num->term)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a0 :term)))))))
           ((((==>) :bool->bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FVT :term->num->bool) (a1 :term))) (EMPTY :num->bool)))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form) (a1 :term))
              ((numeral :num->term)
               (((termval :(num->num)->term->num) (v :num->num))
                (a1 :term))))))))
         ((((==>) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((((UNION) :(num->bool)->(num->bool)->num->bool)
               ((FVT :term->num->bool) (a0 :term)))
              ((FVT :term->num->bool) (a1 :term)))) (EMPTY :num->bool)))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form)
             ((((**) :term->term->term) (a0 :term)) (a1 :term)))
            ((numeral :num->term)
             ((((*) :num->num->num)
               (((termval :(num->num)->term->num) (v :num->num))
                (a0 :term)))
              (((termval :(num->num)->term->num) (v :num->num))
               (a1 :term)))))))))))))) [22]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,10,16;
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a :term).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :(num->bool)->(num->bool)->bool)
                ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
             ((((=) :num->num->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (a :term))) (n :num))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) (a :term))
             ((numeral :num->term) (n :num))))))))
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
            ((((=) :num->num->bool)
              ((SUC :num->num)
               (((termval :(num->num)->term->num) (v :num->num))
                (a :term)))) (n :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) ((Suc :term->term) (a :term)))
            ((numeral :num->term) (n :num)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :(num->bool)->(num->bool)->bool)
                     ((FVT :term->num->bool) (a0 :term)))
                    (EMPTY :num->bool)))
                  ((((=) :num->num->bool)
                    (((termval :(num->num)->term->num) (v :num->num))
                     (a0 :term))) (n :num))))
                ((((|--) :(form->bool)->form->bool)
                  ((((INSERT) :form->(form->bool)->form->bool)
                    (robinson :form)) (EMPTY :form->bool)))
                 ((((===) :term->term->form) (a0 :term))
                  ((numeral :num->term) (n :num))))))))
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((FVT :term->num->bool) (a1 :term)))
                   (EMPTY :num->bool)))
                 ((((=) :num->num->bool)
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a1 :term))) (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((===) :term->term->form) (a1 :term))
                 ((numeral :num->term) (n :num)))))))))
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((FVT :term->num->bool) (a0 :term)))
                   ((FVT :term->num->bool) (a1 :term))))
                 (EMPTY :num->bool)))
               ((((=) :num->num->bool)
                 ((((+) :num->num->num)
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a0 :term)))
                  (((termval :(num->num)->term->num) (v :num->num))
                   (a1 :term)))) (n :num))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form)
                ((((++) :term->term->term) (a0 :term)) (a1 :term)))
               ((numeral :num->term) (n :num)))))))))))))
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((FVT :term->num->bool) (a0 :term)))
                   (EMPTY :num->bool)))
                 ((((=) :num->num->bool)
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a0 :term))) (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((===) :term->term->form) (a0 :term))
                 ((numeral :num->term) (n :num))))))))
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :(num->bool)->(num->bool)->bool)
                   ((FVT :term->num->bool) (a1 :term)))
                  (EMPTY :num->bool)))
                ((((=) :num->num->bool)
                  (((termval :(num->num)->term->num) (v :num->num))
                   (a1 :term))) (n :num))))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((===) :term->term->form) (a1 :term))
                ((numeral :num->term) (n :num)))))))))
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :(num->bool)->(num->bool)->bool)
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((FVT :term->num->bool) (a0 :term)))
                  ((FVT :term->num->bool) (a1 :term))))
                (EMPTY :num->bool)))
              ((((=) :num->num->bool)
                ((((*) :num->num->num)
                  (((termval :(num->num)->term->num) (v :num->num))
                   (a0 :term)))
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a1 :term)))) (n :num))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form)
               ((((**) :term->term->term) (a0 :term)) (a1 :term)))
              ((numeral :num->term) (n :num)))))))))))))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(!n. p /\\\\ (x = n) ==> P n) <=> p ==> P x\"),\n      (MESON_TAC [])) in\nREWRITE_TAC [lemma]"),22;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         (n :num)))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) (Z :term))
         ((numeral :num->term) (n :num))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a :term).
       ((((==>) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :(num->bool)->(num->bool)->bool)
                 ((FVT :term->num->bool) (a :term)))
                (EMPTY :num->bool)))
              ((((=) :num->num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a :term))) (n :num))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form) (a :term))
              ((numeral :num->term) (n :num))))))))
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :(num->bool)->(num->bool)->bool)
                ((FVT :term->num->bool) (a :term))) (EMPTY :num->bool)))
             ((((=) :num->num->bool)
               ((SUC :num->num)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a :term)))) (n :num))))
           ((((|--) :(form->bool)->form->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (robinson :form)) (EMPTY :form->bool)))
            ((((===) :term->term->form) ((Suc :term->term) (a :term)))
             ((numeral :num->term) (n :num)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((FVT :term->num->bool) (a0 :term)))
                     (EMPTY :num->bool)))
                   ((((=) :num->num->bool)
                     (((termval :(num->num)->term->num) (v :num->num))
                      (a0 :term))) (n :num))))
                 ((((|--) :(form->bool)->form->bool)
                   ((((INSERT) :form->(form->bool)->form->bool)
                     (robinson :form)) (EMPTY :form->bool)))
                  ((((===) :term->term->form) (a0 :term))
                   ((numeral :num->term) (n :num))))))))
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :(num->bool)->(num->bool)->bool)
                     ((FVT :term->num->bool) (a1 :term)))
                    (EMPTY :num->bool)))
                  ((((=) :num->num->bool)
                    (((termval :(num->num)->term->num) (v :num->num))
                     (a1 :term))) (n :num))))
                ((((|--) :(form->bool)->form->bool)
                  ((((INSERT) :form->(form->bool)->form->bool)
                    (robinson :form)) (EMPTY :form->bool)))
                 ((((===) :term->term->form) (a1 :term))
                  ((numeral :num->term) (n :num)))))))))
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :(num->bool)->(num->bool)->bool)
                   ((((UNION) :(num->bool)->(num->bool)->num->bool)
                     ((FVT :term->num->bool) (a0 :term)))
                    ((FVT :term->num->bool) (a1 :term))))
                  (EMPTY :num->bool)))
                ((((=) :num->num->bool)
                  ((((+) :num->num->num)
                    (((termval :(num->num)->term->num) (v :num->num))
                     (a0 :term)))
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a1 :term)))) (n :num))))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((===) :term->term->form)
                 ((((++) :term->term->term) (a0 :term)) (a1 :term)))
                ((numeral :num->term) (n :num)))))))))))))
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :(num->bool)->(num->bool)->bool)
                     ((FVT :term->num->bool) (a0 :term)))
                    (EMPTY :num->bool)))
                  ((((=) :num->num->bool)
                    (((termval :(num->num)->term->num) (v :num->num))
                     (a0 :term))) (n :num))))
                ((((|--) :(form->bool)->form->bool)
                  ((((INSERT) :form->(form->bool)->form->bool)
                    (robinson :form)) (EMPTY :form->bool)))
                 ((((===) :term->term->form) (a0 :term))
                  ((numeral :num->term) (n :num))))))))
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((FVT :term->num->bool) (a1 :term)))
                   (EMPTY :num->bool)))
                 ((((=) :num->num->bool)
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a1 :term))) (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((===) :term->term->form) (a1 :term))
                 ((numeral :num->term) (n :num)))))))))
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((FVT :term->num->bool) (a0 :term)))
                   ((FVT :term->num->bool) (a1 :term))))
                 (EMPTY :num->bool)))
               ((((=) :num->num->bool)
                 ((((*) :num->num->num)
                   (((termval :(num->num)->term->num) (v :num->num))
                    (a0 :term)))
                  (((termval :(num->num)->term->num) (v :num->num))
                   (a1 :term)))) (n :num))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form)
                ((((**) :term->term->term) (a0 :term)) (a1 :term)))
               ((numeral :num->term) (n :num))))))))))))))) [24]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,23;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FVT :term->num->bool) (Z :term))) (EMPTY :num->bool)))
         ((((=) :num->num->bool)
           (((termval :(num->num)->term->num) (v :num->num)) (Z :term)))
          (n :num))))
       ((((|--) :(form->bool)->form->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (robinson :form))
          (EMPTY :form->bool)))
        ((((===) :term->term->form) (Z :term))
         ((numeral :num->term) (n :num))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(a :num).
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FVT :term->num->bool) ((V :num->term) (a :num))))
              (EMPTY :num->bool)))
            ((((=) :num->num->bool)
              (((termval :(num->num)->term->num) (v :num->num))
               ((V :num->term) (a :num)))) (n :num))))
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (robinson :form)) (EMPTY :form->bool)))
           ((((===) :term->term->form) ((V :num->term) (a :num)))
            ((numeral :num->term) (n :num))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a :term).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((FVT :term->num->bool) (a :term)))
                 (EMPTY :num->bool)))
               ((((=) :num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a :term))) (n :num))))
             ((((|--) :(form->bool)->form->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (robinson :form)) (EMPTY :form->bool)))
              ((((===) :term->term->form) (a :term))
               ((numeral :num->term) (n :num))))))))
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :(num->bool)->(num->bool)->bool)
                 ((FVT :term->num->bool) ((Suc :term->term) (a :term))))
                (EMPTY :num->bool)))
              ((((=) :num->num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 ((Suc :term->term) (a :term)))) (n :num))))
            ((((|--) :(form->bool)->form->bool)
              ((((INSERT) :form->(form->bool)->form->bool)
                (robinson :form)) (EMPTY :form->bool)))
             ((((===) :term->term->form) ((Suc :term->term) (a :term)))
              ((numeral :num->term) (n :num)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :(num->bool)->(num->bool)->bool)
                       ((FVT :term->num->bool) (a0 :term)))
                      (EMPTY :num->bool)))
                    ((((=) :num->num->bool)
                      (((termval :(num->num)->term->num) (v :num->num))
                       (a0 :term))) (n :num))))
                  ((((|--) :(form->bool)->form->bool)
                    ((((INSERT) :form->(form->bool)->form->bool)
                      (robinson :form)) (EMPTY :form->bool)))
                   ((((===) :term->term->form) (a0 :term))
                    ((numeral :num->term) (n :num))))))))
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((FVT :term->num->bool) (a1 :term)))
                     (EMPTY :num->bool)))
                   ((((=) :num->num->bool)
                     (((termval :(num->num)->term->num) (v :num->num))
                      (a1 :term))) (n :num))))
                 ((((|--) :(form->bool)->form->bool)
                   ((((INSERT) :form->(form->bool)->form->bool)
                     (robinson :form)) (EMPTY :form->bool)))
                  ((((===) :term->term->form) (a1 :term))
                   ((numeral :num->term) (n :num)))))))))
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((FVT :term->num->bool)
                     ((((++) :term->term->term) (a0 :term)) (a1 :term))))
                   (EMPTY :num->bool)))
                 ((((=) :num->num->bool)
                   (((termval :(num->num)->term->num) (v :num->num))
                    ((((++) :term->term->term) (a0 :term)) (a1 :term))))
                  (n :num))))
               ((((|--) :(form->bool)->form->bool)
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (robinson :form)) (EMPTY :form->bool)))
                ((((===) :term->term->form)
                  ((((++) :term->term->term) (a0 :term)) (a1 :term)))
                 ((numeral :num->term) (n :num)))))))))))))
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((FVT :term->num->bool) (a0 :term)))
                     (EMPTY :num->bool)))
                   ((((=) :num->num->bool)
                     (((termval :(num->num)->term->num) (v :num->num))
                      (a0 :term))) (n :num))))
                 ((((|--) :(form->bool)->form->bool)
                   ((((INSERT) :form->(form->bool)->form->bool)
                     (robinson :form)) (EMPTY :form->bool)))
                  ((((===) :term->term->form) (a0 :term))
                   ((numeral :num->term) (n :num))))))))
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :(num->bool)->(num->bool)->bool)
                     ((FVT :term->num->bool) (a1 :term)))
                    (EMPTY :num->bool)))
                  ((((=) :num->num->bool)
                    (((termval :(num->num)->term->num) (v :num->num))
                     (a1 :term))) (n :num))))
                ((((|--) :(form->bool)->form->bool)
                  ((((INSERT) :form->(form->bool)->form->bool)
                    (robinson :form)) (EMPTY :form->bool)))
                 ((((===) :term->term->form) (a1 :term))
                  ((numeral :num->term) (n :num)))))))))
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :(num->bool)->(num->bool)->bool)
                   ((FVT :term->num->bool)
                    ((((**) :term->term->term) (a0 :term)) (a1 :term))))
                  (EMPTY :num->bool)))
                ((((=) :num->num->bool)
                  (((termval :(num->num)->term->num) (v :num->num))
                   ((((**) :term->term->term) (a0 :term)) (a1 :term))))
                 (n :num))))
              ((((|--) :(form->bool)->form->bool)
                ((((INSERT) :form->(form->bool)->form->bool)
                  (robinson :form)) (EMPTY :form->bool)))
               ((((===) :term->term->form)
                 ((((**) :term->term->term) (a0 :term)) (a1 :term)))
                ((numeral :num->term) (n :num)))))))))))))))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termval; FVT; NOT_INSERT_EMPTY]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),25;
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
  ("@binding:Arithmetic/sigmacomplete.ml:254:4:FORMSUBST_FORMSUBST_SAME_NONE:0", {miz|(((!) :(term->bool)->bool)
 (\(s :term).
  (((!) :(term->bool)->bool)
   (\(t :term).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (t :term)))
             ((((INSERT) :num->(num->bool)->num->bool) (x :num))
              (EMPTY :num->bool))))
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (s :term))) (EMPTY :num->bool))))
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (s :term)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))
             (p :form))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (t :term)))) (p :form)))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (t :term)))
             ((((INSERT) :num->(num->bool)->num->bool) (x :num))
              (EMPTY :num->bool))))
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (s :term))) (EMPTY :num->bool))))
         (((!) :(form->bool)->bool)
          (\(p :form).
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (t :term)))
               (p :form))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))) (p :form)))))))))))) [2]
  proof
    let x be num;
    let s t be term;
    ((((==>) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((FVT :term->num->bool) (s :term))) (EMPTY :num->bool)))
     ((((==>) :bool->bool->bool)
       ((((=) :(num->bool)->(num->bool)->bool)
         ((FVT :term->num->bool) (t :term)))
        ((((INSERT) :num->(num->bool)->num->bool) (x :num))
         (EMPTY :num->bool))))
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((=) :form->form->bool)
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (s :term)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num))
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (t :term)))) (p :form))))))) [3]
    proof
      assume (FVT:term->num->bool) (s:term) = {} [4];
      assume (FVT:term->num->bool) (t:term) = {(x:num)} [5];
      (((!) :(num->bool)->bool)
       (\(y :num).
        (((safe_for :num->(num->term)->bool) (y :num))
         ((((|=>) :num->term->num->term) (x :num))
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (x :num)) (s :term)))
           (t :term)))))) [6]
      proof
        let y be num;
        (y:num) IN
        {(x':num) | ?(y:num).
                        (y:num) IN (FVT:term->num->bool) (t:term) /\
                        (x':num) IN
                        (FVT:term->num->bool)
                        (if (y:num) = (x:num)
                         then (s:term)
                         else (V:num->term) (y:num))}
        ==> (x:num) = (y:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC [FVT]),5,4;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SAFE_FOR_ASSIGN; TERMSUBST_FVT; ASSIGN]),5,4,7;
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(y :num).
          (((safe_for :num->(num->term)->bool) (y :num))
           ((((|=>) :num->term->num->term) (x :num))
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (t :term)))))))
       (((!) :(form->bool)->bool)
        (\(p :form).
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (s :term)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))
             (p :form))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (t :term)))) (p :form)))))) [8]
      proof
        assume (((!) :(num->bool)->bool)
                (\(y :num).
                 (((safe_for :num->(num->term)->bool) (y :num))
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term)))))) [9];
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :form->form->bool)
              ((((===) :term->term->form)
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (a0 :term))))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                 (a1 :term)))))
             ((((===) :term->term->form)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (a0 :term)))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (t :term)))) (a1 :term)))))))) [10]
        proof
          let a0 a1 be term;
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (y :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (y :num))))) [11]
          proof
            let y be num;
            ((((==>) :bool->bool->bool)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))
              ((((COND :bool->term->term->term) (T :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [12]
            proof
              assume (y:num) = (x:num) [13];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,13;
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (y :num)) (x :num))))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                ((V :num->term) (y :num))))
              ((((COND :bool->term->term->term) (F :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [14]
            proof
              assume ~((y:num) = (x:num)) [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,15;
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (y :num)) (x :num)))
                 (t :term)) ((V :num->term) (y :num)))))
             ((((COND :bool->term->term->term)
                ((((=) :num->num->bool) (y :num)) (x :num)))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) ((V :num->term) (y :num)))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,9,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ASSIGN]),5,4,9,16;
          (((!) :(num->bool)->bool)
           (\(x' :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (x' :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (x' :num))))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),5,4,9,11;
          ((((=) :(num->term)->(num->term)->bool)
            ((((o) :(term->term)->(num->term)->num->term)
              ((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term))))
             ((((|=>) :num->term->num->term) (x :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (t :term)))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; FUN_EQ_THM]),5,4,9,17;
          ((((=) :(term->term)->(term->term)->bool)
            ((termsubst :(num->term)->term->term)
             ((((o) :(term->term)->(num->term)->num->term)
               ((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term))))
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))))
           ((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (x :num))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (t :term))))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,9,18;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a0 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,19;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a0 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,20;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a1 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,19;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a1 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (BINOP_TAC),5,4,9,21,23;
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :form->form->bool)
              ((((<<) :term->term->form)
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (a0 :term))))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                 (a1 :term)))))
             ((((<<) :term->term->form)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (a0 :term)))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (t :term)))) (a1 :term)))))))) [24]
        proof
          let a0 a1 be term;
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (y :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (y :num))))) [25]
          proof
            let y be num;
            ((((==>) :bool->bool->bool)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))
              ((((COND :bool->term->term->term) (T :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [26]
            proof
              assume (y:num) = (x:num) [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,27;
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (y :num)) (x :num))))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                ((V :num->term) (y :num))))
              ((((COND :bool->term->term->term) (F :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [28]
            proof
              assume ~((y:num) = (x:num)) [29];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,29;
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (y :num)) (x :num)))
                 (t :term)) ((V :num->term) (y :num)))))
             ((((COND :bool->term->term->term)
                ((((=) :num->num->bool) (y :num)) (x :num)))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) ((V :num->term) (y :num)))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,9,26,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ASSIGN]),5,4,9,30;
          (((!) :(num->bool)->bool)
           (\(x' :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (x' :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (x' :num))))) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),5,4,9,25;
          ((((=) :(num->term)->(num->term)->bool)
            ((((o) :(term->term)->(num->term)->num->term)
              ((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term))))
             ((((|=>) :num->term->num->term) (x :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (t :term)))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; FUN_EQ_THM]),5,4,9,31;
          ((((=) :(term->term)->(term->term)->bool)
            ((termsubst :(num->term)->term->term)
             ((((o) :(term->term)->(num->term)->num->term)
               ((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term))))
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))))
           ((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (x :num))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (t :term))))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,9,32;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a0 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,33;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a0 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,34;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a1 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,33;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a1 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,36;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (BINOP_TAC),5,4,9,35,37;
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :form->form->bool)
              ((((<<=) :term->term->form)
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (a0 :term))))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                 (a1 :term)))))
             ((((<<=) :term->term->form)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (a0 :term)))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (t :term)))) (a1 :term)))))))) [38]
        proof
          let a0 a1 be term;
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (y :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (y :num))))) [39]
          proof
            let y be num;
            ((((==>) :bool->bool->bool)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))
              ((((COND :bool->term->term->term) (T :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [40]
            proof
              assume (y:num) = (x:num) [41];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,41;
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (y :num)) (x :num))))
             ((((=) :term->term->bool)
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                ((V :num->term) (y :num))))
              ((((COND :bool->term->term->term) (F :bool))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term))) ((V :num->term) (y :num))))) [42]
            proof
              assume ~((y:num) = (x:num)) [43];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),5,4,9,43;
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (y :num)) (x :num)))
                 (t :term)) ((V :num->term) (y :num)))))
             ((((COND :bool->term->term->term)
                ((((=) :num->num->bool) (y :num)) (x :num)))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) ((V :num->term) (y :num)))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,9,40,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ASSIGN]),5,4,9,44;
          (((!) :(num->bool)->bool)
           (\(x' :num).
            ((((=) :term->term->bool)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((((|=>) :num->term->num->term) (x :num)) (t :term))
                (x' :num))))
             (((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term))) (x' :num))))) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),5,4,9,39;
          ((((=) :(num->term)->(num->term)->bool)
            ((((o) :(term->term)->(num->term)->num->term)
              ((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term))))
             ((((|=>) :num->term->num->term) (x :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (t :term)))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; FUN_EQ_THM]),5,4,9,45;
          ((((=) :(term->term)->(term->term)->bool)
            ((termsubst :(num->term)->term->term)
             ((((o) :(term->term)->(num->term)->num->term)
               ((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term))))
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))))
           ((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (x :num))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (t :term))))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,9,46;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a0 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,47;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a0 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a0 :term))) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,48;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((o) :(term->term)->(num->term)->num->term)
                ((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               ((((|=>) :num->term->num->term) (x :num)) (t :term))))
             (a1 :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,9,47;
          ((((=) :term->term->bool)
            (((termsubst :(num->term)->term->term)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (a1 :term))))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (a1 :term))) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,9,50;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (BINOP_TAC),5,4,9,49,51;
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0 :term).
            (((!) :(term->bool)->bool)
             (\(a1 :term).
              ((((=) :form->form->bool)
                ((((===) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a0 :term))))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term))) (a1 :term)))))
               ((((===) :term->term->form)
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a0 :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term)))) (a1 :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0 :term).
             (((!) :(term->bool)->bool)
              (\(a1 :term).
               ((((=) :form->form->bool)
                 ((((<<) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a0 :term))))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a1 :term)))))
                ((((<<) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a0 :term)))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a1 :term)))))))))
          (((!) :(term->bool)->bool)
           (\(a0 :term).
            (((!) :(term->bool)->bool)
             (\(a1 :term).
              ((((=) :form->form->bool)
                ((((<<=) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a0 :term))))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term))) (a1 :term)))))
               ((((<<=) :term->term->form)
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a0 :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term)))) (a1 :term)))))))))) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),5,4,9,10,24,38;
        (((!) :(num->bool)->bool)
         (\(y :num).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (p :form))))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (p :form))))
             ((((=) :form->form->bool)
               (((!! :num->form->form) (y :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (y :num)) ((V :num->term) (y :num)))
                   ((((|=>) :num->term->num->term) (x :num)) (s :term))))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (y :num)) ((V :num->term) (y :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term)))) (p :form)))))
              (((!! :num->form->form) (y :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (y :num)) ((V :num->term) (y :num)))
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term))))) (p :form))))))))) [53]
        proof
          let y be num;
          let p be form;
          ((((==>) :bool->bool->bool)
            ((((=) :form->form->bool)
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                (p :form))))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term)))) (p :form))))
           ((((=) :form->form->bool)
             (((!! :num->form->form) (y :num))
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (y :num))
                  ((V :num->term) (y :num)))
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (y :num)) ((V :num->term) (y :num)))
                  ((((|=>) :num->term->num->term) (x :num)) (t :term))))
                (p :form)))))
            (((!! :num->form->form) (y :num))
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (y :num))
                 ((V :num->term) (y :num)))
                ((((|=>) :num->term->num->term) (x :num))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (t :term))))) (p :form))))) [54]
          proof
            assume ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (p :form))))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (p :form))) [55];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (thenl_ (ASM_CASES_TAC (parse_term "y:num = x"))
  [then_ (ASM_REWRITE_TAC [assign; VALMOD_VALMOD_BASIC])
     (SIMP_TAC [VALMOD_TRIVIAL; FORMSUBST_TRIV]);
  then_
    (then_
       (then_
          (SUBGOAL_THEN (parse_term "!u. (y |-> V y) (x |=> u) = (x |=> u)")
             (fun th -> ASM_REWRITE_TAC [th])) GEN_TAC)
       (MATCH_MP_TAC VALMOD_TRIVIAL)) (ASM_REWRITE_TAC [ASSIGN])]),5,4,9,55;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,9,54;
        (((!) :(num->bool)->bool)
         (\(a0 :num).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (a1 :form))))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (a1 :form))))
             ((((=) :form->form->bool)
               (((!! :num->form->form) (a0 :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (a0 :num)))
                   ((((|=>) :num->term->num->term) (x :num)) (s :term))))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a0 :num)) ((V :num->term) (a0 :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term)))) (a1 :form)))))
              (((!! :num->form->form) (a0 :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (a0 :num)))
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term))))) (a1 :form))))))))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:num"; parse_term "p:form"]),5,4,9,53;
        (((!) :(num->bool)->bool)
         (\(y :num).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (p :form))))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (p :form))))
             ((((=) :form->form->bool)
               (((?? :num->form->form) (y :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (y :num)) ((V :num->term) (y :num)))
                   ((((|=>) :num->term->num->term) (x :num)) (s :term))))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (y :num)) ((V :num->term) (y :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term)))) (p :form)))))
              (((?? :num->form->form) (y :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (y :num)) ((V :num->term) (y :num)))
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term))))) (p :form))))))))) [57]
        proof
          let y be num;
          let p be form;
          ((((==>) :bool->bool->bool)
            ((((=) :form->form->bool)
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                (p :form))))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (t :term)))) (p :form))))
           ((((=) :form->form->bool)
             (((?? :num->form->form) (y :num))
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (y :num))
                  ((V :num->term) (y :num)))
                 ((((|=>) :num->term->num->term) (x :num)) (s :term))))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (y :num)) ((V :num->term) (y :num)))
                  ((((|=>) :num->term->num->term) (x :num)) (t :term))))
                (p :form)))))
            (((?? :num->form->form) (y :num))
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (y :num))
                 ((V :num->term) (y :num)))
                ((((|=>) :num->term->num->term) (x :num))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (t :term))))) (p :form))))) [58]
          proof
            assume ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (p :form))))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (p :form))) [59];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (thenl_ (ASM_CASES_TAC (parse_term "y:num = x"))
  [then_ (ASM_REWRITE_TAC [assign; VALMOD_VALMOD_BASIC])
     (SIMP_TAC [VALMOD_TRIVIAL; FORMSUBST_TRIV]);
  then_
    (then_
       (then_
          (SUBGOAL_THEN (parse_term "!u. (y |-> V y) (x |=> u) = (x |=> u)")
             (fun th -> ASM_REWRITE_TAC [th])) GEN_TAC)
       (MATCH_MP_TAC VALMOD_TRIVIAL)) (ASM_REWRITE_TAC [ASSIGN])]),5,4,9,59;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,9,58;
        (((!) :(num->bool)->bool)
         (\(a0 :num).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num)) (t :term)))
                  (a1 :form))))
               (((formsubst :(num->term)->form->form)
                 ((((|=>) :num->term->num->term) (x :num))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))) (t :term)))) (a1 :form))))
             ((((=) :form->form->bool)
               (((?? :num->form->form) (a0 :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (a0 :num)))
                   ((((|=>) :num->term->num->term) (x :num)) (s :term))))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a0 :num)) ((V :num->term) (a0 :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term)))) (a1 :form)))))
              (((?? :num->form->form) (a0 :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (a0 :num)))
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term))))) (a1 :form))))))))) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:num"; parse_term "p:form"]),5,4,9,57;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(a0 :num).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a1 :form))))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a1 :form))))
               ((((=) :form->form->bool)
                 (((!! :num->form->form) (a0 :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term)))) (a1 :form)))))
                (((!! :num->form->form) (a0 :num))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a0 :num)) ((V :num->term) (a0 :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term))))) (a1 :form))))))))))
         (((!) :(num->bool)->bool)
          (\(a0 :num).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term))) (a1 :form))))
                (((formsubst :(num->term)->form->form)
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term)))) (a1 :form))))
              ((((=) :form->form->bool)
                (((?? :num->form->form) (a0 :num))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a0 :num)) ((V :num->term) (a0 :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term))))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term)))) (a1 :form)))))
               (((?? :num->form->form) (a0 :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (a0 :num)))
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term))))) (a1 :form)))))))))) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,9,56,60;
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :form->form->bool)
                  ((((===) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) (a0 :term))))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a1 :term)))))
                 ((((===) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term)))) (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a1 :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((=) :form->form->bool)
                   ((((<<) :term->term->form)
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (a0 :term))))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) (a1 :term)))))
                  ((((<<) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (a0 :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term)))) (a1 :term)))))))))
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :form->form->bool)
                  ((((<<=) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) (a0 :term))))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a1 :term)))))
                 ((((<<=) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term)))) (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a1 :term)))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(a0 :num).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a1 :form))))
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a1 :form))))
                ((((=) :form->form->bool)
                  (((!! :num->form->form) (a0 :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term)))) (a1 :form)))))
                 (((!! :num->form->form) (a0 :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term))))) (a1 :form))))))))))
          (((!) :(num->bool)->bool)
           (\(a0 :num).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a1 :form))))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a1 :form))))
               ((((=) :form->form->bool)
                 (((?? :num->form->form) (a0 :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term)))) (a1 :form)))))
                (((?? :num->form->form) (a0 :num))
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a0 :num)) ((V :num->term) (a0 :num)))
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term))))) (a1 :form))))))))))) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,9,52,61;
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0 :term).
            (((!) :(term->bool)->bool)
             (\(a1 :term).
              ((((=) :form->form->bool)
                ((((===) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a0 :term))))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (t :term))) (a1 :term)))))
               ((((===) :term->term->form)
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a0 :term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term))) (t :term)))) (a1 :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0 :term).
             (((!) :(term->bool)->bool)
              (\(a1 :term).
               ((((=) :form->form->bool)
                 ((((<<) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a0 :term))))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term))) (a1 :term)))))
                ((((<<) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a0 :term)))
                 (((termsubst :(num->term)->term->term)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term)))) (a1 :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :form->form->bool)
                  ((((<<=) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) (a0 :term))))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term))) (a1 :term)))))
                 ((((<<=) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term)))) (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term)))) (a1 :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (a1 :form))))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (a1 :form))))
                  ((((=) :form->form->bool)
                    (((!! :num->form->form) (a0 :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         ((((|=>) :num->term->num->term) (x :num))
                          (t :term)))) (a1 :form)))))
                   (((!! :num->form->form) (a0 :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       ((((|=>) :num->term->num->term) (x :num))
                        (((termsubst :(num->term)->term->term)
                          ((((|=>) :num->term->num->term) (x :num))
                           (s :term))) (t :term))))) (a1 :form))))))))))
            (((!) :(num->bool)->bool)
             (\(a0 :num).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) (a1 :form))))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term)))) (a1 :form))))
                 ((((=) :form->form->bool)
                   (((?? :num->form->form) (a0 :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term)))) (a1 :form)))))
                  (((?? :num->form->form) (a0 :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term))))) (a1 :form))))))))))))) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(p /\\ q /\\ r) /\\ s ==> p /\\ q /\\ r /\\ s"))),5,4,9,62;
        ((((/\) :bool->bool->bool)
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (False :form))))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (False :form))))
         ((((/\) :bool->bool->bool)
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (t :term)))
               (True :form))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))) (True :form))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term)))
                    ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term))))
                  ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term)))
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term))))
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(a0 :term).
                (((!) :(term->bool)->bool)
                 (\(a1 :term).
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term)))
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term)))))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term))))
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (a :form))))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (a :form))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) ((Not :form->form) (a :form)))))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term))))
                    ((Not :form->form) (a :form))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term))) (a0 :form))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term)))) (a0 :form))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term)))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (t :term))) (a1 :form))))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (((termsubst :(num->term)->term->term)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term))) (t :term)))) (a1 :form)))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term)))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (t :term)))
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (((termsubst :(num->term)->term->term)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term))) (t :term))))
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0 :form).
                   (((!) :(form->bool)->bool)
                    (\(a1 :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a0 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a0 :form))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term))) (a1 :form))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term)))) (a1 :form)))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (s :term)))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (t :term)))
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form)))))
                       (((formsubst :(num->term)->form->form)
                         ((((|=>) :num->term->num->term) (x :num))
                          (((termsubst :(num->term)->term->term)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term))) (t :term))))
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(a0 :form).
                    (((!) :(form->bool)->bool)
                     (\(a1 :form).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a0 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a0 :form))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a1 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a1 :form)))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term)))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (t :term)))
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (((termsubst :(num->term)->term->term)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term))) (t :term))))
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(a0 :form).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term)))
                              (((formsubst :(num->term)->form->form)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (t :term))) (a0 :form))))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (((termsubst :(num->term)->term->term)
                                 ((((|=>) :num->term->num->term)
                                   (x :num)) (s :term))) (t :term))))
                             (a0 :form))))
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a1 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a1 :form)))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term)))
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term))))
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a0 :num).
                      (((!) :(form->bool)->bool)
                       (\(a1 :form).
                        ((((==>) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a1 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a1 :form))))
                         ((((=) :form->form->bool)
                           (((!! :num->form->form) (a0 :num))
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (a0 :num)))
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))))
                             (((formsubst :(num->term)->form->form)
                               (((((|->) :num->term->(num->term)->num->term)
                                  (a0 :num))
                                 ((V :num->term) (a0 :num)))
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (t :term)))) (a1 :form)))))
                          (((!! :num->form->form) (a0 :num))
                           (((formsubst :(num->term)->form->form)
                             (((((|->) :num->term->(num->term)->num->term)
                                (a0 :num)) ((V :num->term) (a0 :num)))
                              ((((|=>) :num->term->num->term) (x :num))
                               (((termsubst :(num->term)->term->term)
                                 ((((|=>) :num->term->num->term)
                                   (x :num)) (s :term))) (t :term)))))
                            (a1 :form))))))))))
                   (((!) :(num->bool)->bool)
                    (\(a0 :num).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a1 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a1 :form))))
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (((formsubst :(num->term)->form->form)
                             (((((|->) :num->term->(num->term)->num->term)
                                (a0 :num)) ((V :num->term) (a0 :num)))
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))))
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (a0 :num)))
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term)))) (a1 :form)))))
                         (((?? :num->form->form) (a0 :num))
                          (((formsubst :(num->term)->form->form)
                            (((((|->) :num->term->(num->term)->num->term)
                               (a0 :num)) ((V :num->term) (a0 :num)))
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term)))))
                           (a1 :form)))))))))))))))))))) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [formsubst]),5,4,9,63;
        ((((/\) :bool->bool->bool)
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (False :form))))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (False :form))))
         ((((/\) :bool->bool->bool)
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (t :term)))
               (True :form))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))) (True :form))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (s :term)))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (t :term)))
                    ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
                 (((formsubst :(num->term)->form->form)
                   ((((|=>) :num->term->num->term) (x :num))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term))) (t :term))))
                  ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (s :term)))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (t :term)))
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
                  (((formsubst :(num->term)->form->form)
                    ((((|=>) :num->term->num->term) (x :num))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term))) (t :term))))
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(a0 :term).
                (((!) :(term->bool)->bool)
                 (\(a1 :term).
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term)))
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term)))))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term))))
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (s :term)))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (t :term))) (a :form))))
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term))) (t :term)))) (a :form))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      ((((|=>) :num->term->num->term) (x :num))
                       (s :term)))
                     (((formsubst :(num->term)->form->form)
                       ((((|=>) :num->term->num->term) (x :num))
                        (t :term))) ((Not :form->form) (a :form)))))
                   (((formsubst :(num->term)->form->form)
                     ((((|=>) :num->term->num->term) (x :num))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         (s :term))) (t :term))))
                    ((Not :form->form) (a :form))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term))) (a0 :form))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term)))) (a0 :form))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term)))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (t :term))) (a1 :form))))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (((termsubst :(num->term)->term->term)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term))) (t :term)))) (a1 :form)))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         ((((|=>) :num->term->num->term) (x :num))
                          (s :term)))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (t :term)))
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))))
                      (((formsubst :(num->term)->form->form)
                        ((((|=>) :num->term->num->term) (x :num))
                         (((termsubst :(num->term)->term->term)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term))) (t :term))))
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0 :form).
                   (((!) :(form->bool)->bool)
                    (\(a1 :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a0 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a0 :form))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term))) (a1 :form))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term)))) (a1 :form)))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (s :term)))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (t :term)))
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form)))))
                       (((formsubst :(num->term)->form->form)
                         ((((|=>) :num->term->num->term) (x :num))
                          (((termsubst :(num->term)->term->term)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term))) (t :term))))
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(a0 :form).
                    (((!) :(form->bool)->bool)
                     (\(a1 :form).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a0 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a0 :form))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a1 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a1 :form)))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (s :term)))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (t :term)))
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        (((formsubst :(num->term)->form->form)
                          ((((|=>) :num->term->num->term) (x :num))
                           (((termsubst :(num->term)->term->term)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term))) (t :term))))
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(a0 :form).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term)))
                              (((formsubst :(num->term)->form->form)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (t :term))) (a0 :form))))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (((termsubst :(num->term)->term->term)
                                 ((((|=>) :num->term->num->term)
                                   (x :num)) (s :term))) (t :term))))
                             (a0 :form))))
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a1 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a1 :form)))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term)))
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term))))
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a0 :num).
                      (((!) :(form->bool)->bool)
                       (\(a1 :form).
                        ((((==>) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term)))
                             (((formsubst :(num->term)->form->form)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (t :term))) (a1 :form))))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (((termsubst :(num->term)->term->term)
                                ((((|=>) :num->term->num->term)
                                  (x :num)) (s :term))) (t :term))))
                            (a1 :form))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term)))
                             (((!! :num->form->form) (a0 :num))
                              (a1 :form)))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))))))))
                   (((!) :(num->bool)->bool)
                    (\(a0 :num).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (s :term)))
                            (((formsubst :(num->term)->form->form)
                              ((((|=>) :num->term->num->term) (x :num))
                               (t :term))) (a1 :form))))
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (((termsubst :(num->term)->term->term)
                               ((((|=>) :num->term->num->term)
                                 (x :num)) (s :term))) (t :term))))
                           (a1 :form))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            ((((|=>) :num->term->num->term) (x :num))
                             (s :term)))
                           (((formsubst :(num->term)->form->form)
                             ((((|=>) :num->term->num->term) (x :num))
                              (t :term)))
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form)))))
                         (((formsubst :(num->term)->form->form)
                           ((((|=>) :num->term->num->term) (x :num))
                            (((termsubst :(num->term)->term->term)
                              ((((|=>) :num->term->num->term) (x :num))
                               (s :term))) (t :term))))
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form)))))))))))))))))))) [65]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FORMSUBST_SAFE_FOR; SAFE_FOR_ASSIGN; IN_SING; NOT_IN_EMPTY]),5,4,9,64;
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (s :term)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (p :form))))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (t :term)))) (p :form))))) [66]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC form_INDUCT),5,4,9,65;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,9,66;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!y. safe_for y (x |=> termsubst (x |=> s) t)")
  ASSUME_TAC),5,4,6,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FVT :term->num->bool) (t :term)))
             ((((INSERT) :num->(num->bool)->num->bool) (x :num))
              (EMPTY :num->bool))))
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FVT :term->num->bool) (s :term))) (EMPTY :num->bool))))
         (((!) :(form->bool)->bool)
          (\(p :form).
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (s :term)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (t :term)))
               (p :form))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               (((termsubst :(num->term)->term->term)
                 ((((|=>) :num->term->num->term) (x :num)) (s :term)))
                (t :term)))) (p :form)))))))))))) [67]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),67;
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

let SIGMAPI1_COMPLETE = prove
 (`!v p b. sigmapi b 1 p /\ closed p
           ==> (b /\ holds v p ==> {robinson} |-- p) /\
               (~b /\ ~holds v p ==> {robinson} |-- p --> False)`,
  let lemma1 = prove
   (`!x n p. (!m. m < n ==> {robinson} |-- formsubst (x |=> numeral m) p)
             ==> {robinson} |-- !!x (V x << numeral n --> p)`,
    GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `p:form` THEN DISCH_TAC THEN
    REWRITE_TAC[numeral] THENL
     [ASM_MESON_TAC[gen; imp_trans; ex_falso; not_lt_0]; ALL_TAC] THEN
    MATCH_MP_TAC gen THEN MATCH_MP_TAC num_cases_rule THEN
    EXISTS_TAC `x:num`  THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[formsubst] THEN MATCH_MP_TAC add_assum THEN
      REWRITE_TAC[GSYM numeral] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[formsubst; termsubst; TERMSUBST_NUMERAL; ASSIGN] THEN
    TRANS_TAC imp_trans `V x << numeral n` THEN
    CONJ_TAC THENL [MESON_TAC[suc_lt_eq; iff_imp1]; ALL_TAC] THEN
    MATCH_MP_TAC spec_var THEN EXISTS_TAC `x:num` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN
    ASM_REWRITE_TAC[LT_SUC] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhs o rand) FORMSUBST_FORMSUBST_SAME_NONE o
      rand o snd) THEN
    REWRITE_TAC[FVT; FVT_NUMERAL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[termsubst; ASSIGN; numeral]) in
  let lemma2 = prove
   (`!x n p. (!m. m <= n ==> {robinson} |-- formsubst (x |=> numeral m) p)
             ==> {robinson} |-- !!x (V x <<= numeral n --> p)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`x:num`; `SUC n`; `p:form`] lemma1) THEN
    ASM_REWRITE_TAC[LT_SUC_LE] THEN DISCH_TAC THEN MATCH_MP_TAC gen THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP spec_var) THEN REWRITE_TAC[numeral] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] imp_trans) THEN
    MESON_TAC[iff_imp1; le_iff_lt]) in
  let lemma3 = prove
   (`!v x t p.
          FVT t = {} /\
          (!m. m < termval v t
               ==> {robinson} |-- formsubst (x |=> numeral m) p)
          ==> {robinson} |-- !!x (V x << t --> p)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC gen THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP spec_var o MATCH_MP lemma1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] imp_trans) THEN
    MATCH_MP_TAC iff_imp1 THEN MATCH_MP_TAC cong_lt THEN
    REWRITE_TAC[axiom_eqrefl] THEN MATCH_MP_TAC SIGMA1_COMPLETE_TERM THEN
    ASM_MESON_TAC[])
  and lemma4 = prove
   (`!v x t p.
          FVT t = {} /\
          (!m. m <= termval v t
               ==> {robinson} |-- formsubst (x |=> numeral m) p)
          ==> {robinson} |-- !!x (V x <<= t --> p)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC gen THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP spec_var o MATCH_MP lemma2) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] imp_trans) THEN
    MATCH_MP_TAC iff_imp1 THEN MATCH_MP_TAC cong_le THEN
    REWRITE_TAC[axiom_eqrefl] THEN MATCH_MP_TAC SIGMA1_COMPLETE_TERM THEN
    ASM_MESON_TAC[])
  and lemma5 = prove
   (`!A x p q. A |-- !!x (p --> Not q) ==> A |-- !!x (Not(p && q))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC gen THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP spec_var) THEN
    REWRITE_TAC[canonize_clauses] THEN
    MESON_TAC[imp_trans; axiom_not; iff_imp1; iff_imp2]) in
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[closed] THEN
  WF_INDUCT_TAC `complexity p` THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`p:form`,`p:form`) THEN
  MATCH_MP_TAC form_INDUCT THEN
  REWRITE_TAC[SIGMAPI_CLAUSES; complexity; ARITH] THEN
  REWRITE_TAC[MESON[] `(if p then q else F) <=> p /\ q`] THEN
  ONCE_REWRITE_TAC
   [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j /\ k /\ l <=>
       (a /\ b) /\ (c /\ d /\ e) /\ f /\ (g /\ h /\ i /\ j) /\ (k /\ l)`] THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[holds] THEN
    MESON_TAC[imp_refl; truth];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s:term`; `t:term`] THEN
    DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `b:bool` THEN
    REWRITE_TAC[FV; EMPTY_UNION] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`v:num->num`; `t:term`; `termval v t`]
        SIGMA1_COMPLETE_TERM) THEN
    MP_TAC(ISPECL [`v:num->num`; `s:term`; `termval v s`]
        SIGMA1_COMPLETE_TERM) THEN
    ASM_REWRITE_TAC[IMP_IMP] THENL
     [DISCH_THEN(MP_TAC o MATCH_MP cong_eq);
      DISCH_THEN(MP_TAC o MATCH_MP cong_lt);
      DISCH_THEN(MP_TAC o MATCH_MP cong_le)] THEN
    STRIP_TAC THEN REWRITE_TAC[holds; NOT_LE; NOT_LT] THEN
    (REPEAT STRIP_TAC THENL
      [FIRST_X_ASSUM(MATCH_MP_TAC o
         MATCH_MP(REWRITE_RULE[IMP_CONJ] modusponens) o MATCH_MP iff_imp2);
       FIRST_X_ASSUM(MATCH_MP_TAC o
         MATCH_MP(REWRITE_RULE[IMP_CONJ] imp_trans) o MATCH_MP iff_imp1)]) THEN
    ASM_SIMP_TAC[ATOM_EQ_FALSE; ATOM_EQ_TRUE; ATOM_LT_FALSE; ATOM_LT_TRUE;
                 ATOM_LE_FALSE; ATOM_LE_TRUE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:form` THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `p:form`) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
    X_GEN_TAC `b:bool` THEN REWRITE_TAC[FV] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `~b`) THEN ASM_REWRITE_TAC[holds] THEN
    BOOL_CASES_TAC `b:bool` THEN CANONIZE_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`p:form`; `q:form`] THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_TAC THEN  X_GEN_TAC `b:bool` THEN REWRITE_TAC[FV; EMPTY_UNION] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
     MP_TAC(SPEC `p:form` th) THEN MP_TAC(SPEC `q:form` th)) THEN
    (ANTS_TAC THENL [ARITH_TAC; ALL_TAC]) THEN
    ONCE_REWRITE_TAC[TAUT `p ==> q ==> r <=> q ==> p ==> r`] THEN
    (ANTS_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[IMP_IMP]]) THEN
    ASM_REWRITE_TAC[holds; canonize_clauses] THENL
     [DISCH_THEN(CONJUNCTS_THEN(MP_TAC o SPEC `b:bool`));
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o SPEC `b:bool`));
      DISCH_THEN(CONJUNCTS_THEN2
       (MP_TAC o SPEC `~b`) (MP_TAC o SPEC `b:bool`));
      DISCH_THEN(CONJUNCTS_THEN(fun th ->
        MP_TAC(SPEC `~b` th) THEN MP_TAC(SPEC `b:bool` th)))] THEN
    ASM_REWRITE_TAC[] THEN BOOL_CASES_TAC `b:bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CANONIZE_TAC THEN
    TRY(FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (TAUT
         `~(p <=> q) ==> (p /\ ~q ==> r) /\ (~p /\ q ==> s) ==> r \/ s`)) THEN
        REPEAT STRIP_TAC THEN CANONIZE_TAC) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:num`; `p:form`] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[canonize_clauses; holds] THEN
  DISCH_TAC THEN X_GEN_TAC `b:bool` THENL
   [BOOL_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC; FV] THEN
      ONCE_REWRITE_TAC[IMP_CONJ] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`q:form`; `t:term`] THEN DISCH_THEN
       (CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC) ASSUME_TAC) THEN
      REWRITE_TAC[SIGMAPI_CLAUSES; FV; holds] THEN
      (ASM_CASES_TAC `FVT t = {}` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      (ASM_CASES_TAC `FV(q) SUBSET {x}` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
      ABBREV_TAC `n = termval v t` THEN
      ASM_SIMP_TAC[TERMVAL_VALMOD_OTHER; termval; VALMOD] THENL
       [DISCH_TAC THEN MATCH_MP_TAC lemma3;
        DISCH_TAC THEN MATCH_MP_TAC lemma4] THEN
      EXISTS_TAC `v:num->num` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `formsubst (x |=> numeral m) q`) THEN
      REWRITE_TAC[complexity; COMPLEXITY_FORMSUBST] THEN
      (ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(MP_TAC o SPEC `T`)]) THEN
      REWRITE_TAC[IMP_IMP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SIGMAPI_FORMSUBST] THEN
      REWRITE_TAC[FORMSUBST_FV; ASSIGN] THEN
      REPLICATE_TAC 2 (ONCE_REWRITE_TAC[COND_RAND]) THEN
      REWRITE_TAC[FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING] THEN
      (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[HOLDS_FORMSUBST] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HOLDS_VALUATION THEN
      X_GEN_TAC `y:num` THEN
      (ASM_CASES_TAC `y:num = x` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      ASM_REWRITE_TAC[o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL];
      STRIP_TAC THEN REWRITE_TAC[NOT_FORALL_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC imp_trans THEN
      EXISTS_TAC `formsubst (x |=> numeral n) p` THEN REWRITE_TAC[ispec] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `formsubst (x |=> numeral n) p`) THEN
      REWRITE_TAC[COMPLEXITY_FORMSUBST; ARITH_RULE `n < n + 1`] THEN
      DISCH_THEN(MP_TAC o SPEC `F`) THEN
      ASM_SIMP_TAC[SIGMAPI_FORMSUBST; IMP_IMP] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `FV (!! x p) = {}` THEN
        REWRITE_TAC[FV; FORMSUBST_FV; SET_RULE
         `s DELETE a = {} <=> s = {} \/ s = {a}`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_SING; EMPTY_GSPEC;
                        ASSIGN; UNWIND_THM2; FVT_NUMERAL];
        UNDISCH_TAC `~holds((x |-> n) v) p` THEN
        REWRITE_TAC[HOLDS_FORMSUBST; CONTRAPOS_THM] THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HOLDS_VALUATION THEN
        RULE_ASSUM_TAC(REWRITE_RULE[FV]) THEN X_GEN_TAC `y:num` THEN
        ASM_CASES_TAC `y:num = x` THENL [ALL_TAC; ASM SET_TAC[]] THEN
        ASM_REWRITE_TAC[o_THM; ASSIGN; VALMOD; TERMVAL_NUMERAL]]];
    BOOL_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[FV] THEN STRIP_TAC THEN
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `formsubst (x |=> numeral n) (Not p)`) THEN
      REWRITE_TAC[COMPLEXITY_FORMSUBST; complexity] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o SPEC `F`)] THEN
      ASM_SIMP_TAC[IMP_IMP; SIGMAPI_CLAUSES; SIGMAPI_FORMSUBST] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FORMSUBST_FV; ASSIGN] THEN
        REPLICATE_TAC 2 (ONCE_REWRITE_TAC[COND_RAND]) THEN
        REWRITE_TAC[FVT_NUMERAL; NOT_IN_EMPTY; FVT; FV; IN_SING] THEN
        (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
        UNDISCH_TAC `holds ((x |-> n) v) p` THEN
        REWRITE_TAC[formsubst; holds; HOLDS_FORMSUBST] THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HOLDS_VALUATION THEN
        RULE_ASSUM_TAC(REWRITE_RULE[FV]) THEN X_GEN_TAC `y:num` THEN
        ASM_CASES_TAC `y:num = x` THENL [ALL_TAC; ASM SET_TAC[]] THEN
        ASM_REWRITE_TAC[o_THM; ASSIGN; VALMOD; TERMVAL_NUMERAL];
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] imp_trans) THEN
        REWRITE_TAC[ispec]];
      REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC; FV] THEN
      ONCE_REWRITE_TAC[IMP_CONJ] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`q:form`; `t:term`] THEN DISCH_THEN
       (CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC) ASSUME_TAC) THEN
      REWRITE_TAC[SIGMAPI_CLAUSES; FV; holds] THEN
      (ASM_CASES_TAC `FVT t = {}` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      (ASM_CASES_TAC `FV(q) SUBSET {x}` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
      ABBREV_TAC `n = termval v t` THEN
      ASM_SIMP_TAC[TERMVAL_VALMOD_OTHER; termval; VALMOD] THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
      DISCH_TAC THEN MATCH_MP_TAC lemma5 THENL
       [MATCH_MP_TAC lemma3; MATCH_MP_TAC lemma4] THEN
      EXISTS_TAC `v:num->num` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `formsubst (x |=> numeral m) (Not q)`) THEN
      REWRITE_TAC[complexity; COMPLEXITY_FORMSUBST] THEN
      (ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(MP_TAC o SPEC `T`)]) THEN
      REWRITE_TAC[IMP_IMP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SIGMAPI_FORMSUBST; SIGMAPI_CLAUSES] THEN
      REWRITE_TAC[FORMSUBST_FV; FV; ASSIGN] THEN
      REPLICATE_TAC 2 (ONCE_REWRITE_TAC[COND_RAND]) THEN
      REWRITE_TAC[FVT_NUMERAL; NOT_IN_EMPTY; FVT; IN_SING] THEN
      (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[HOLDS_FORMSUBST; holds; CONTRAPOS_THM] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HOLDS_VALUATION THEN
      X_GEN_TAC `y:num` THEN
      (ASM_CASES_TAC `y:num = x` THENL [ALL_TAC; ASM SET_TAC[]]) THEN
      ASM_REWRITE_TAC[o_DEF; ASSIGN; VALMOD; TERMVAL_NUMERAL]]]);;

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

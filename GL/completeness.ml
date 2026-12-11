(* ========================================================================= *)
(* Proof of the modal completeness of the provability logic GL.              *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Iterated conjunction of formulae.                                         *)
(* ------------------------------------------------------------------------- *)

let CONJLIST = new_recursive_definition list_RECURSION
  `CONJLIST [] = True /\
   (!p X. CONJLIST (CONS p X) = if X = [] then p else p && CONJLIST X)`;;

let CONJLIST_IMP_MEM = Miz3_inline.prove
 (`!p X. MEM p X ==> |-- (CONJLIST X --> p)`,
  ("@binding:GL/completeness.ml:15:4:CONJLIST_IMP_MEM:0", {miz|!(p:form) (X:(form)list).
    (MEM:form->(form)list->bool) (p:form) (X:(form)list)
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (p:form)) [1]
proof
  let p be form;
  (MEM:form->(form)list->bool) (p:form) []
  ==> (|-- :form->bool) ((CONJLIST:(form)list->form) [] --> (p:form)) [2]
    by REWRITE_TAC [MEM; CONJLIST];
  !(h:form) (t:(form)list).
      ((MEM:form->(form)list->bool) (p:form) (t:(form)list)
       ==> (|-- :form->bool)
           ((CONJLIST:(form)list->form) (t:(form)list) --> (p:form)))
      ==> (MEM:form->(form)list->bool) (p:form)
          ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list)) -->
           (p:form)) [3]
  proof
    let h be form;
    let t be (form)list;
    assume (MEM:form->(form)list->bool) (p:form) (t:(form)list)
           ==> (|-- :form->bool)
               ((CONJLIST:(form)list->form) (t:(form)list) -->
                (p:form)) [4];
    (p:form) = (h:form)
    ==> (|-- :form->bool)
        ((if (t:(form)list) = []
          then (h:form)
          else (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) -->
         (p:form)) [5]
    proof
      assume (p:form) = (h:form) [6];
      (t:(form)list) = [] ==> (|-- :form->bool) ((p:form) --> (p:form)) [7]
      proof
        assume (t:(form)list) = [] [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [GL_imp_refl_th; GL_and_left_th]),4,8;
      ~((t:(form)list) = [])
      ==> (|-- :form->bool)
          ((p:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
           (p:form)) [9]
      proof
        assume ~((t:(form)list) = []) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [GL_imp_refl_th; GL_and_left_th]),4,10;
      (|-- :form->bool)
      ((if (t:(form)list) = []
        then (p:form)
        else (p:form) && (CONJLIST:(form)list->form) (t:(form)list)) -->
       (p:form)) [11] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM ((o) SUBST_ALL_TAC GSYM)),4,6,11;
    (MEM:form->(form)list->bool) (p:form) (t:(form)list)
    ==> (|-- :form->bool)
        ((if (t:(form)list) = []
          then (h:form)
          else (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) -->
         (p:form)) [12]
    proof
      assume (MEM:form->(form)list->bool) (p:form) (t:(form)list) [13];
      (t:(form)list) = [] ==> (|-- :form->bool) ((h:form) --> (p:form)) [14]
      proof
        assume (t:(form)list) = [] [15];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEM]),4,13,15;
      ~((t:(form)list) = [])
      ==> (|-- :form->bool)
          ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
           (p:form)) [16]
      proof
        assume ~((t:(form)list) = []) [17];
        (|-- :form->bool)
        ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
         (CONJLIST:(form)list->form) (t:(form)list)) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MATCH_ACCEPT_TAC GL_and_right_th),4,13,17;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (t:(form)list) --> (p:form)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,13,17;
        (|-- :form->bool)
        ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
         (CONJLIST:(form)list->form) (t:(form)list)) /\
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (t:(form)list) --> (p:form)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,13,17,18,19;
        ?(q:form).
            (|-- :form->bool)
            ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
             (q:form)) /\
            (|-- :form->bool) ((q:form) --> (p:form)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "CONJLIST t")),4,13,17,20;
        (|-- :form->bool)
        ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
         (p:form)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,13,17,21;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,13,17,22;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,13,14,16;
    (p:form) = (h:form) \/
    (MEM:form->(form)list->bool) (p:form) (t:(form)list)
    ==> (|-- :form->bool)
        ((if (t:(form)list) = []
          then (h:form)
          else (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) -->
         (p:form)) [23] by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; CONJLIST]),4,23;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let CONJLIST_MONO = Miz3_inline.prove
 (`!X Y. (!p. MEM p Y ==> MEM p X) ==> |-- (CONJLIST X --> CONJLIST Y)`,
  ("@binding:GL/completeness.ml:25:4:CONJLIST_MONO:0", {miz|!(X:(form)list) (Y:(form)list).
    (!(p:form).
         (MEM:form->(form)list->bool) (p:form) (Y:(form)list)
         ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (CONJLIST:(form)list->form) (Y:(form)list)) [1]
proof
  let X be (form)list;
  (|-- :form->bool)
  ((CONJLIST:(form)list->form) (X:(form)list) --> (True:form)) [2]
    by MESON_TAC [GL_add_assum; GL_truth_th];
  (!(p:form).
       (MEM:form->(form)list->bool) (p:form) []
       ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
  ==> (|-- :form->bool)
      ((CONJLIST:(form)list->form) (X:(form)list) -->
       (CONJLIST:(form)list->form) []) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; CONJLIST]),2;
  !(h:form) (t:(form)list).
      ((!(p:form).
            (MEM:form->(form)list->bool) (p:form) (t:(form)list)
            ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
       ==> (|-- :form->bool)
           ((CONJLIST:(form)list->form) (X:(form)list) -->
            (CONJLIST:(form)list->form) (t:(form)list)))
      ==> (!(p:form).
               (MEM:form->(form)list->bool) (p:form)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list))
               ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) -->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) [4]
  proof
    let h be form;
    let t be (form)list;
    assume (!(p:form).
                (MEM:form->(form)list->bool) (p:form) (t:(form)list)
                ==> (MEM:form->(form)list->bool) (p:form)
                    (X:(form)list))
           ==> (|-- :form->bool)
               ((CONJLIST:(form)list->form) (X:(form)list) -->
                (CONJLIST:(form)list->form) (t:(form)list)) [5];
    (t:(form)list) = []
    ==> (!(p:form).
             (p:form) = (h:form) \/
             (MEM:form->(form)list->bool) (p:form) (t:(form)list)
             ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (h:form)) [6]
    proof
      assume (t:(form)list) = [] [7];
      ((!(p:form).
            (MEM:form->(form)list->bool) (p:form) []
            ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
       ==> (|-- :form->bool)
           ((CONJLIST:(form)list->form) (X:(form)list) -->
            (CONJLIST:(form)list->form) []))
      ==> (!(p:form).
               (p:form) = (h:form) \/
               (MEM:form->(form)list->bool) (p:form) []
               ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) --> (h:form)) [8]
      proof
        assume (!(p:form).
                    (MEM:form->(form)list->bool) (p:form) []
                    ==> (MEM:form->(form)list->bool) (p:form)
                        (X:(form)list))
               ==> (|-- :form->bool)
                   ((CONJLIST:(form)list->form) (X:(form)list) -->
                    (CONJLIST:(form)list->form) []) [9];
        (!(p:form).
             (p:form) = (h:form)
             ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
        ==> (|-- :form->bool)
            ((CONJLIST:(form)list->form) (X:(form)list) --> (h:form)) [10]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC [CONJLIST_IMP_MEM]),9;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM]),9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM SUBST_VAR_TAC),5,7,8;
    ~((t:(form)list) = [])
    ==> (!(p:form).
             (p:form) = (h:form) \/
             (MEM:form->(form)list->bool) (p:form) (t:(form)list)
             ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [11]
    proof
      assume ~((t:(form)list) = []) [12];
      (!(p:form).
           (p:form) = (h:form) \/
           (MEM:form->(form)list->bool) (p:form) (t:(form)list)
           ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) -->
           (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [13]
      proof
        assume !(p:form).
                   (p:form) = (h:form) \/
                   (MEM:form->(form)list->bool) (p:form) (t:(form)list)
                   ==> (MEM:form->(form)list->bool) (p:form)
                       (X:(form)list) [14];
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (h:form)) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CONJLIST_IMP_MEM]),5,12,14;
        !(p:form).
            (MEM:form->(form)list->bool) (p:form) (t:(form)list)
            ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list) [16]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),12,14;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (CONJLIST:(form)list->form) (t:(form)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,12,14,16;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (h:form)) /\
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (CONJLIST:(form)list->form) (t:(form)list)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,12,14,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_and_intro),5,12,14,18;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,12,13;
    (!(p:form).
         (p:form) = (h:form) \/
         (MEM:form->(form)list->bool) (p:form) (t:(form)list)
         ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (if (t:(form)list) = []
          then (h:form)
          else (h:form) && (CONJLIST:(form)list->form) (t:(form)list))) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; CONJLIST]),5,19;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let CONJLIST_CONS = Miz3_inline.prove
 (`!p X. |-- (CONJLIST (CONS p X) <-> p && CONJLIST X)`,
  ("@binding:GL/completeness.ml:37:4:CONJLIST_CONS:0", {miz|!(p:form) (X:(form)list).
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (p:form) (X:(form)list)) <->
     (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) [1]
proof
  let p be form;
  let X be (form)list;
  (X:(form)list) = []
  ==> (|-- :form->bool)
      ((p:form) <->
       (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) [2]
  proof
    assume (X:(form)list) = [] [3];
    (|-- :form->bool) ((p:form) && (True:form) <-> (p:form)) [4]
      from MATCH_ACCEPT_TAC GL_and_rigth_true_th;
    (|-- :form->bool) ((p:form) <-> (p:form) && (True:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),4;
    (|-- :form->bool)
    ((p:form) <-> (p:form) && (CONJLIST:(form)list->form) []) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST]),5;
    (|-- :form->bool)
    ((p:form) <->
     (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM SUBST1_TAC),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GL_iff_refl_th]),3,7;
  ~((X:(form)list) = [])
  ==> (|-- :form->bool)
      ((p:form) && (CONJLIST:(form)list->form) (X:(form)list) <->
       (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) [8]
  proof
    assume ~((X:(form)list) = []) [9];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GL_iff_refl_th]),9;
  (|-- :form->bool)
  ((if (X:(form)list) = []
    then (p:form)
    else (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) <->
   (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST]),10;
|miz}));;

let CONJLIST_IMP_HEAD = Miz3_inline.prove
 (`!p X. |-- (CONJLIST (CONS p X) --> p)`,
  ("@binding:GL/completeness.ml:44:4:CONJLIST_IMP_HEAD:0", {miz|!(p:form) (X:(form)list).
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (p:form) (X:(form)list)) -->
     (p:form)) [1]
proof
  !(X:(form)list) (p:form).
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (p:form) (X:(form)list)) -->
       (p:form)) [2]
  proof
    let X be (form)list;
    let p be form;
    (X:(form)list) = [] ==> (|-- :form->bool) ((p:form) --> (p:form)) [3]
    proof
      assume (X:(form)list) = [] [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_imp_refl_th]),4;
    ~((X:(form)list) = [])
    ==> (|-- :form->bool)
        ((p:form) && (CONJLIST:(form)list->form) (X:(form)list) -->
         (p:form)) [5]
    proof
      assume ~((X:(form)list) = []) [6];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GL_and_left_th]),6;
    (|-- :form->bool)
    ((if (X:(form)list) = []
      then (p:form)
      else (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) -->
     (p:form)) [7] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONJLIST_IMP_TAIL = Miz3_inline.prove
 (`!p X. |-- (CONJLIST (CONS p X) --> CONJLIST X)`,
  ("@binding:GL/completeness.ml:50:4:CONJLIST_IMP_TAIL:0", {miz|!(p:form) (X:(form)list).
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (p:form) (X:(form)list)) -->
     (CONJLIST:(form)list->form) (X:(form)list)) [1]
proof
  let p be form;
  let X be (form)list;
  (X:(form)list) = []
  ==> (|-- :form->bool)
      ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) [2]
  proof
    assume (X:(form)list) = [] [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CONJLIST; GL_imp_clauses]),3;
  ~((X:(form)list) = [])
  ==> (|-- :form->bool)
      ((p:form) && (CONJLIST:(form)list->form) (X:(form)list) -->
       (CONJLIST:(form)list->form) (X:(form)list)) [4]
  proof
    assume ~((X:(form)list) = []) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GL_and_right_th]),5;
  (|-- :form->bool)
  ((if (X:(form)list) = []
    then (p:form)
    else (p:form) && (CONJLIST:(form)list->form) (X:(form)list)) -->
   (CONJLIST:(form)list->form) (X:(form)list)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST]),6;
|miz}));;

let HEAD_TAIL_IMP_CONJLIST = Miz3_inline.prove
 (`!p h t. |-- (p --> h) /\ |-- (p --> CONJLIST t)
           ==> |-- (p --> CONJLIST (CONS h t))`,
  ("@binding:GL/completeness.ml:56:4:HEAD_TAIL_IMP_CONJLIST:0", {miz|!(p:form) (h:form) (t:(form)list).
    (|-- :form->bool) ((p:form) --> (h:form)) /\
    (|-- :form->bool)
    ((p:form) --> (CONJLIST:(form)list->form) (t:(form)list))
    ==> (|-- :form->bool)
        ((p:form) -->
         (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [1]
proof
  !(p:form) (h:form) (t:(form)list).
      (|-- :form->bool)
      ((p:form) --> (CONJLIST:(form)list->form) (t:(form)list))
      ==> (|-- :form->bool) ((p:form) --> (h:form))
      ==> (|-- :form->bool)
          ((p:form) -->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) [2]
  proof
    let p h be form;
    let t be (form)list;
    assume (|-- :form->bool)
           ((p:form) --> (CONJLIST:(form)list->form) (t:(form)list)) [3];
    assume (|-- :form->bool) ((p:form) --> (h:form)) [4];
    (t:(form)list) = [] ==> (|-- :form->bool) ((p:form) --> (h:form)) [5]
    proof
      assume (t:(form)list) = [] [6];
    qed by MIZ3_HOL_CONTEXT ["ph"; "pt"; ""] (ASM_REWRITE_TAC []),4,3,6;
    ~((t:(form)list) = [])
    ==> (|-- :form->bool)
        ((p:form) -->
         (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [7]
    proof
      assume ~((t:(form)list) = []) [8];
    qed
      by MIZ3_HOL_CONTEXT ["ph"; "pt"; ""] (ASM_SIMP_TAC [GL_and_intro]),4,3,8;
    (|-- :form->bool)
    ((p:form) -->
     (if (t:(form)list) = []
      then (h:form)
      else (h:form) && (CONJLIST:(form)list->form) (t:(form)list))) [9]
      by MIZ3_HOL_BRANCHES ["ph"; "pt"] 2 (COND_CASES_TAC),4,3,5,7;
  qed by MIZ3_HOL_BRANCHES ["ph"; "pt"] 1 (REWRITE_TAC [CONJLIST]),4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!p h t; ph pt"),2;
|miz}));;

let IMP_CONJLIST = Miz3_inline.prove
 (`!p X. |-- (p --> CONJLIST X) <=> (!q. MEM q X ==> |-- (p --> q))`,
  ("@binding:GL/completeness.ml:62:4:IMP_CONJLIST:0", {miz|!(p:form) (X:(form)list).
    (|-- :form->bool)
    ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) =
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (X:(form)list)
         ==> (|-- :form->bool) ((p:form) --> (q:form))) [1]
proof
  let p be form;
  !(X:(form)list) (q:form).
      (MEM:form->(form)list->bool) (q:form) (X:(form)list)
      ==> (|-- :form->bool)
          ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list))
      ==> (|-- :form->bool) ((p:form) --> (q:form)) [2]
  proof
    let X be (form)list;
    let q be form;
    assume (MEM:form->(form)list->bool) (q:form) (X:(form)list) [3];
    assume (|-- :form->bool)
           ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) [4];
    (|-- :form->bool)
    ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) /\
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> (q:form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),4,3;
    ?(q':form).
        (|-- :form->bool) ((p:form) --> (q':form)) /\
        (|-- :form->bool) ((q':form) --> (q:form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "CONJLIST X")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,6;
  !(X:(form)list) (q:form).
      (|-- :form->bool)
      ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) /\
      (MEM:form->(form)list->bool) (q:form) (X:(form)list)
      ==> (|-- :form->bool) ((p:form) --> (q:form)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (|-- :form->bool) ((p:form) --> (CONJLIST:(form)list->form) []) [8]
    from REWRITE_TAC [CONJLIST; GL_imp_clauses];
  (!(q:form).
       (MEM:form->(form)list->bool) (q:form) []
       ==> (|-- :form->bool) ((p:form) --> (q:form)))
  ==> (|-- :form->bool) ((p:form) --> (CONJLIST:(form)list->form) []) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM]),8;
  !(h:form) (t:(form)list).
      ((!(q:form).
            (MEM:form->(form)list->bool) (q:form) (t:(form)list)
            ==> (|-- :form->bool) ((p:form) --> (q:form)))
       ==> (|-- :form->bool)
           ((p:form) --> (CONJLIST:(form)list->form) (t:(form)list)))
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list))
               ==> (|-- :form->bool) ((p:form) --> (q:form)))
      ==> (|-- :form->bool)
          ((p:form) -->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) [10]
  proof
    let h be form;
    let t be (form)list;
    assume (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                ==> (|-- :form->bool) ((p:form) --> (q:form)))
           ==> (|-- :form->bool)
               ((p:form) -->
                (CONJLIST:(form)list->form) (t:(form)list)) [11];
    (!(q:form).
         (q:form) = (h:form) \/
         (MEM:form->(form)list->bool) (q:form) (t:(form)list)
         ==> (|-- :form->bool) ((p:form) --> (q:form)))
    ==> (|-- :form->bool)
        ((p:form) -->
         (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [12]
    proof
      assume !(q:form).
                 (q:form) = (h:form) \/
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (|-- :form->bool) ((p:form) --> (q:form)) [13];
      (|-- :form->bool) ((p:form) --> (h:form)) /\
      (|-- :form->bool)
      ((p:form) --> (CONJLIST:(form)list->form) (t:(form)list)) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HEAD_TAIL_IMP_CONJLIST),11,13,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM]),11,12;
  !(X:(form)list).
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (X:(form)list)
           ==> (|-- :form->bool) ((p:form) --> (q:form)))
      ==> (|-- :form->bool)
          ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) [15]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),9,10;
  (!(X:(form)list) (q:form).
       (|-- :form->bool)
       ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list)) /\
       (MEM:form->(form)list->bool) (q:form) (X:(form)list)
       ==> (|-- :form->bool) ((p:form) --> (q:form))) /\
  (!(X:(form)list).
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (X:(form)list)
            ==> (|-- :form->bool) ((p:form) --> (q:form)))
       ==> (|-- :form->bool)
           ((p:form) --> (CONJLIST:(form)list->form) (X:(form)list))) [16]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,15;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(!X q. |-- (p --> CONJLIST X) /\\ MEM q X ==> |-- (p --> q)) /\\\n     (!X. (!q. MEM q X ==> |-- (p --> q)) ==> |-- (p --> CONJLIST X))")
  (fun th -> MESON_TAC [th])),16;
|miz}));;

let CONJLIST_IMP_SUBLIST = Miz3_inline.prove
 (`!X Y. Y SUBLIST X ==> |-- (CONJLIST X --> CONJLIST Y)`,
  ("@binding:GL/completeness.ml:77:4:CONJLIST_IMP_SUBLIST:0", {miz|!(X:(form)list) (Y:(form)list).
    (Y:(form)list) SUBLIST (X:(form)list)
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (CONJLIST:(form)list->form) (Y:(form)list)) [1]
proof
  !(X:(form)list) (Y:(form)list).
      (!(x:form).
           (MEM:form->(form)list->bool) (x:form) (Y:(form)list)
           ==> (MEM:form->(form)list->bool) (x:form) (X:(form)list))
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (Y:(form)list)
               ==> (|-- :form->bool)
                   ((CONJLIST:(form)list->form) (X:(form)list) -->
                    (q:form))) [2] by MESON_TAC [CONJLIST_IMP_MEM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBLIST; IMP_CONJLIST]),2;
|miz}));;

let CONJLIST_IMP = Miz3_inline.prove
 (`!l m.
     (!p. MEM p m ==> ?q. MEM q l /\ |-- (q --> p))
     ==> |-- (CONJLIST l --> CONJLIST m)`,
  ("@binding:GL/completeness.ml:81:4:CONJLIST_IMP:0", {miz|!(l:(form)list) (m:(form)list).
    (!(p:form).
         (MEM:form->(form)list->bool) (p:form) (m:(form)list)
         ==> (?(q:form).
                  (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                  (|-- :form->bool) ((q:form) --> (p:form))))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (l:(form)list) -->
         (CONJLIST:(form)list->form) (m:(form)list)) [1]
proof
  let l be (form)list;
  (!(p:form).
       (MEM:form->(form)list->bool) (p:form) []
       ==> (?(q:form).
                (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                (|-- :form->bool) ((q:form) --> (p:form))))
  ==> (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) -->
       (CONJLIST:(form)list->form) []) [2]
    by REWRITE_TAC [CONJLIST; GL_imp_clauses];
  !(h:form) (t:(form)list).
      ((!(p:form).
            (MEM:form->(form)list->bool) (p:form) (t:(form)list)
            ==> (?(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (l:(form)list) /\
                     (|-- :form->bool) ((q:form) --> (p:form))))
       ==> (|-- :form->bool)
           ((CONJLIST:(form)list->form) (l:(form)list) -->
            (CONJLIST:(form)list->form) (t:(form)list)))
      ==> (!(p:form).
               (MEM:form->(form)list->bool) (p:form)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list))
               ==> (?(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (l:(form)list) /\
                        (|-- :form->bool) ((q:form) --> (p:form))))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (l:(form)list) -->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) [3]
  proof
    let h be form;
    let t be (form)list;
    assume (!(p:form).
                (MEM:form->(form)list->bool) (p:form) (t:(form)list)
                ==> (?(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (l:(form)list) /\
                         (|-- :form->bool) ((q:form) --> (p:form))))
           ==> (|-- :form->bool)
               ((CONJLIST:(form)list->form) (l:(form)list) -->
                (CONJLIST:(form)list->form) (t:(form)list)) [4];
    (!(p:form).
         (MEM:form->(form)list->bool) (p:form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))
         ==> (?(q:form).
                  (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                  (|-- :form->bool) ((q:form) --> (p:form))))
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (l:(form)list) -->
         (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [5]
    proof
      assume !(p:form).
                 (MEM:form->(form)list->bool) (p:form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (t:(form)list))
                 ==> (?(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (l:(form)list) /\
                          (|-- :form->bool) ((q:form) --> (p:form))) [6];
      (?(q:form).
           (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
           (|-- :form->bool) ((q:form) --> (h:form)))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (l:(form)list) --> (h:form)) [7]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [CONJLIST_IMP_MEM; GL_imp_trans]),4;
      ((MEM:form->(form)list->bool) (h:form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))
       ==> (?(q:form).
                (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                (|-- :form->bool) ((q:form) --> (h:form))))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (l:(form)list) --> (h:form)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM]),4,7;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) --> (h:form)) [9]
        by MIZ3_HOL_BRANCHES [""; "hp"] 1 (HYP_TAC "hp: +" (SPEC (parse_term "h:form"))),4,6,8;
      !(p:form).
          (MEM:form->(form)list->bool) (p:form) (t:(form)list)
          ==> (?(q:form).
                   (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                   (|-- :form->bool) ((q:form) --> (p:form))) [10]
      proof
        let p be form;
        assume (MEM:form->(form)list->bool) (p:form) (t:(form)list) [11];
        ((MEM:form->(form)list->bool) (p:form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))
         ==> (?(q:form).
                  (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                  (|-- :form->bool) ((q:form) --> (p:form))))
        ==> (?(q:form).
                 (MEM:form->(form)list->bool) (q:form) (l:(form)list) /\
                 (|-- :form->bool) ((q:form) --> (p:form))) [12]
          by MIZ3_HOL_CONTEXT ["p"] (ASM_REWRITE_TAC [MEM]),11;
      qed
        by MIZ3_HOL_BRANCHES ["hp"; "p"] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:form")))),6,11,12;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) -->
       (CONJLIST:(form)list->form) (t:(form)list)) [13]
        by MIZ3_HOL_BRANCHES [""; "hp"] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,10;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) --> (h:form)) /\
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) -->
       (CONJLIST:(form)list->form) (t:(form)list)) [14]
        by MIZ3_HOL_BRANCHES [""; "hp"] 2 (CONJ_TAC),4,6,9,13;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) -->
       (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [15]
        by MIZ3_HOL_BRANCHES [""; "hp"] 1 (MATCH_MP_TAC GL_and_intro),4,6,14;
      (|-- :form->bool)
      ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [16]
        by MIZ3_HOL_CONTEXT [""; "hp"] (MESON_TAC [CONJLIST_CONS; GL_iff_imp2]),4,6;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (l:(form)list) -->
       (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) /\
      (|-- :form->bool)
      ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) -->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [17]
        by MIZ3_HOL_BRANCHES [""; "hp"] 2 (CONJ_TAC),4,6,15,16;
      ?(q:form).
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (l:(form)list) --> (q:form)) /\
          (|-- :form->bool)
          ((q:form) -->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) [18]
        by MIZ3_HOL_BRANCHES [""; "hp"] 1 (EXISTS_TAC (parse_term "h && CONJLIST t")),4,6,17;
    qed
      by MIZ3_HOL_BRANCHES [""; "hp"] 1 (MATCH_MP_TAC GL_imp_trans),4,6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let CONJLIST_APPEND = Miz3_inline.prove
 (`!l m. |-- (CONJLIST (APPEND l m) <-> CONJLIST l && CONJLIST m)`,
  ("@binding:GL/completeness.ml:100:4:CONJLIST_APPEND:0", {miz|!(l:(form)list) (m:(form)list).
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((APPEND:(form)list->(form)list->(form)list) (l:(form)list)
     (m:(form)list)) <->
     (CONJLIST:(form)list->form) (l:(form)list) &&
     (CONJLIST:(form)list->form) (m:(form)list)) [1]
proof
  !(m:(form)list) (l:(form)list).
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (l:(form)list)
       (m:(form)list)) <->
       (CONJLIST:(form)list->form) (l:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [2]
  proof
    let m be (form)list;
    (|-- :form->bool)
    ((True:form) && (CONJLIST:(form)list->form) (m:(form)list) <->
     (CONJLIST:(form)list->form) (m:(form)list)) [3]
      by MATCH_ACCEPT_TAC GL_and_left_true_th;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (m:(form)list) <->
     (True:form) && (CONJLIST:(form)list->form) (m:(form)list)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),3;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (m:(form)list) <->
     (CONJLIST:(form)list->form) [] &&
     (CONJLIST:(form)list->form) (m:(form)list)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST]),4;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((APPEND:(form)list->(form)list->(form)list) [] (m:(form)list)) <->
     (CONJLIST:(form)list->form) [] &&
     (CONJLIST:(form)list->form) (m:(form)list)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [APPEND]),5;
    !(h:form) (t:(form)list).
        (|-- :form->bool)
        ((CONJLIST:(form)list->form)
         ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
         (m:(form)list)) <->
         (CONJLIST:(form)list->form) (t:(form)list) &&
         (CONJLIST:(form)list->form) (m:(form)list))
        ==> (|-- :form->bool)
            ((CONJLIST:(form)list->form)
             ((APPEND:(form)list->(form)list->(form)list)
              ((CONS:form->(form)list->(form)list) (h:form)
              (t:(form)list))
             (m:(form)list)) <->
             (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list)) &&
             (CONJLIST:(form)list->form) (m:(form)list)) [7]
    proof
      let h be form;
      let t be (form)list;
      assume (|-- :form->bool)
             ((CONJLIST:(form)list->form)
             ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
             (m:(form)list)) <->
             (CONJLIST:(form)list->form) (t:(form)list) &&
             (CONJLIST:(form)list->form) (m:(form)list)) [8];
      (|-- :form->bool) ((h:form) <-> (h:form)) /\
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list)) <->
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_iff_refl_th]),8;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list)) <->
       (h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_and_subst_th),8,9;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [11]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [GL_and_assoc_th; GL_iff_sym]),8;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
       (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [12]
        by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC CONJLIST_CONS),8;
      (|-- :form->bool)
      ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),8,12;
      (|-- :form->bool)
      ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) /\
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (m:(form)list) <->
       (CONJLIST:(form)list->form) (m:(form)list)) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GL_iff_refl_th]),8,13;
      (|-- :form->bool)
      (((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_and_subst_th),8,14;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) /\
      (|-- :form->bool)
      (((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),8,11,15;
      ?(q:form).
          (|-- :form->bool)
          ((h:form) &&
           (CONJLIST:(form)list->form) (t:(form)list) &&
           (CONJLIST:(form)list->form) (m:(form)list) <->
           (q:form)) /\
          (|-- :form->bool)
          ((q:form) <->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list)) &&
           (CONJLIST:(form)list->form) (m:(form)list)) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(h && CONJLIST t) && CONJLIST m")),8,16;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),8,17;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list)) <->
       (h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list)) /\
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form) (t:(form)list) &&
       (CONJLIST:(form)list->form) (m:(form)list) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),8,10,18;
      ?(q:form).
          (|-- :form->bool)
          ((h:form) &&
           (CONJLIST:(form)list->form)
           ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
           (m:(form)list)) <->
           (q:form)) /\
          (|-- :form->bool)
          ((q:form) <->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list)) &&
           (CONJLIST:(form)list->form) (m:(form)list)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "h && (CONJLIST t && CONJLIST m)")),8,19;
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list)) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),8,20;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list))) <->
       (h:form) &&
       (CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list))) /\
      (|-- :form->bool)
      ((h:form) &&
       (CONJLIST:(form)list->form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list)) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJLIST_CONS]),8,21;
      ?(q:form).
          (|-- :form->bool)
          ((CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
           (m:(form)list))) <->
           (q:form)) /\
          (|-- :form->bool)
          ((q:form) <->
           (CONJLIST:(form)list->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list)) &&
           (CONJLIST:(form)list->form) (m:(form)list)) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "h && CONJLIST (APPEND t m)")),8,22;
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form)
       ((APPEND:(form)list->(form)list->(form)list) (t:(form)list)
       (m:(form)list))) <->
       (CONJLIST:(form)list->form)
       ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) &&
       (CONJLIST:(form)list->form) (m:(form)list)) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),8,23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND]),8,24;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (FIX_TAC "m"),2;
|miz}));;

let FALSE_NOT_CONJLIST = Miz3_inline.prove
 (`!X. MEM False X ==> |-- (Not (CONJLIST X))`,
  ("@binding:GL/completeness.ml:118:4:FALSE_NOT_CONJLIST:0", {miz|!(X:(form)list).
    (MEM:form->(form)list->bool) (False:form) (X:(form)list)
    ==> (|-- :form->bool)
        (Not (CONJLIST:(form)list->form) (X:(form)list)) [1]
proof
  let X be (form)list;
  assume (MEM:form->(form)list->bool) (False:form) (X:(form)list) [2];
  (|-- :form->bool)
  ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [3]
    by MIZ3_HOL_BRANCHES ["X"] 1 (MATCH_MP_TAC CONJLIST_IMP_MEM),2,2;
qed by MIZ3_HOL_BRANCHES ["X"] 1 (REWRITE_TAC [GL_not_def]),2,3;
|miz}));;

let CONJLIST_MAP_BOX = Miz3_inline.prove
 (`!l. |-- (CONJLIST (MAP (Box) l) <-> Box (CONJLIST l))`,
  ("@binding:GL/completeness.ml:123:4:CONJLIST_MAP_BOX:0", {miz|!(l:(form)list).
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (l:(form)list)) <->
     Box (CONJLIST:(form)list->form) (l:(form)list)) [1]
proof
  (|-- :form->bool) ((True:form) --> Box (True:form)) /\
  (|-- :form->bool) (Box (True:form) --> (True:form)) [2]
    by SIMP_TAC [GL_add_assum; GL_truth_th; GL_necessitation];
  (|-- :form->bool) ((True:form) <-> Box (True:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_antisym),2;
  (|-- :form->bool)
  ((CONJLIST:(form)list->form)
   ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form) []) <->
   Box (CONJLIST:(form)list->form) []) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJLIST; MAP; GL_iff_refl_th]),3;
  !(h:form) (t:(form)list).
      (|-- :form->bool)
      ((CONJLIST:(form)list->form)
       ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
       (t:(form)list)) <->
       Box (CONJLIST:(form)list->form) (t:(form)list))
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form)
           ((MAP:(form->form)->(form)list->(form)list)
            ((Box):form->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))) <->
           Box (CONJLIST:(form)list->form)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list))) [5]
  proof
    let h be form;
    let t be (form)list;
    assume (|-- :form->bool)
           ((CONJLIST:(form)list->form)
            ((MAP:(form->form)->(form)list->(form)list)
             ((Box):form->form)
            (t:(form)list)) <->
            Box (CONJLIST:(form)list->form) (t:(form)list)) [6];
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (Box (h:form))
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) <->
     Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) [7]
      by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC CONJLIST_CONS),6;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) -->
     Box (h:form)) /\
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) -->
     Box (CONJLIST:(form)list->form) (t:(form)list)) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [GL_and_left_th; GL_and_right_th; GL_iff_imp1; GL_iff_imp2; GL_imp_trans]),6;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) -->
     Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_and_intro),6,8;
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) -->
     Box (h:form)) /\
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) -->
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) [10]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [GL_and_left_th; GL_and_right_th; GL_iff_imp1; GL_iff_imp2; GL_imp_trans]),6;
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) -->
     Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_and_intro),6,10;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) -->
     Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list)) /\
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) -->
     Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) [12] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,9,11;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) <->
     Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_imp_antisym),6,12;
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) <->
     Box ((h:form) && (CONJLIST:(form)list->form) (t:(form)list))) [14]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [GL_box_and_th; GL_box_and_inv_th; GL_imp_antisym]),6;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
     (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [15]
      by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC CONJLIST_CONS),6;
    (|-- :form->bool)
    ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) <->
     (CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),6,15;
    (|-- :form->bool)
    (Box ((h:form) && (CONJLIST:(form)list->form) (t:(form)list) <->
          (CONJLIST:(form)list->form)
          ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_necessitation),6,16;
    (|-- :form->bool)
    (Box ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_box_iff),6,17;
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) <->
     Box ((h:form) && (CONJLIST:(form)list->form) (t:(form)list))) /\
    (|-- :form->bool)
    (Box ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,14,18;
    ?(q:form).
        (|-- :form->bool)
        (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) <->
         (q:form)) /\
        (|-- :form->bool)
        ((q:form) <->
         Box (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Box (h && CONJLIST t)")),6,19;
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),6,20;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) <->
     Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list)) /\
    (|-- :form->bool)
    (Box (h:form) && Box (CONJLIST:(form)list->form) (t:(form)list) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [22]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,13,21;
    ?(q:form).
        (|-- :form->bool)
        (Box (h:form) &&
         (CONJLIST:(form)list->form)
         ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
         (t:(form)list)) <->
         (q:form)) /\
        (|-- :form->bool)
        ((q:form) <->
         Box (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list))) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Box h && Box (CONJLIST t)")),6,22;
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),6,23;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (Box (h:form))
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) <->
     Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) /\
    (|-- :form->bool)
    (Box (h:form) &&
     (CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list)) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [25]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,7,24;
    ?(q:form).
        (|-- :form->bool)
        ((CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (Box (h:form))
         ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
         (t:(form)list))) <->
         (q:form)) /\
        (|-- :form->bool)
        ((q:form) <->
         Box (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list))) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Box h && CONJLIST (MAP (Box) t)")),6,25;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((CONS:form->(form)list->(form)list) (Box (h:form))
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     (t:(form)list))) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_iff_trans),6,26;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
     ((MAP:(form->form)->(form)list->(form)list) ((Box):form->form)
     ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) <->
     Box (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP]),6,27;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,28;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Consistent list of formulas.                                              *)
(* ------------------------------------------------------------------------- *)

let CONSISTENT = new_definition
  `CONSISTENT (l:form list) <=> ~ (|-- (Not (CONJLIST l)))`;;

let CONSISTENT_SING = Miz3_inline.prove
 (`!p. CONSISTENT [p] <=> ~ |-- (Not p)`,
  ("@binding:GL/completeness.ml:152:4:CONSISTENT_SING:0", {miz|!(p:form).
    (CONSISTENT:(form)list->bool) [(p:form)] =
    ~(|-- :form->bool) (Not (p:form)) [1] by REWRITE_TAC [CONSISTENT; CONJLIST];
|miz}));;

let CONSISTENT_LEMMA = Miz3_inline.prove
 (`!X p. MEM p X /\ MEM (Not p) X ==> |-- (Not (CONJLIST X))`,
  ("@binding:GL/completeness.ml:156:4:CONSISTENT_LEMMA:0", {miz|!(X:(form)list) (p:form).
    (MEM:form->(form)list->bool) (p:form) (X:(form)list) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list)
    ==> (|-- :form->bool)
        (Not (CONJLIST:(form)list->form) (X:(form)list)) [1]
proof
  !(p:form) (X:(form)list).
      (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list)
      ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list)
      ==> (|-- :form->bool)
          (Not (CONJLIST:(form)list->form) (X:(form)list)) [2]
  proof
    let p be form;
    let X be (form)list;
    assume (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list) [3];
    assume (MEM:form->(form)list->bool) (p:form) (X:(form)list) [4];
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> (p:form)) /\
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> Not (p:form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CONJLIST_IMP_MEM; GL_imp_trans; GL_and_pair_th]),4,3;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (p:form) && Not (p:form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_and_intro),4,3,5;
    (|-- :form->bool) ((p:form) && Not (p:form) --> (False:form)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [GL_nc_th]),4,3;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (p:form) && Not (p:form)) /\
    (|-- :form->bool) ((p:form) && Not (p:form) --> (False:form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,7;
    ?(q:form).
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (False:form)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p && Not p")),4,3,8;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_not_def]),4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONSISTENT_SUBLIST = Miz3_inline.prove
 (`!X Y. CONSISTENT X /\ Y SUBLIST X ==> CONSISTENT Y`,
  ("@binding:GL/completeness.ml:164:4:CONSISTENT_SUBLIST:0", {miz|!(X:(form)list) (Y:(form)list).
    (CONSISTENT:(form)list->bool) (X:(form)list) /\
    (Y:(form)list) SUBLIST (X:(form)list)
    ==> (CONSISTENT:(form)list->bool) (Y:(form)list) [1]
proof
  let X Y be (form)list;
  (Y:(form)list) SUBLIST (X:(form)list)
  ==> (|-- :form->bool)
      ((CONJLIST:(form)list->form) (Y:(form)list) --> (False:form))
  ==> (|-- :form->bool)
      ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [2]
  proof
    assume (Y:(form)list) SUBLIST (X:(form)list) [3];
    assume (|-- :form->bool)
           ((CONJLIST:(form)list->form) (Y:(form)list) -->
            (False:form)) [4];
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (CONJLIST:(form)list->form) (Y:(form)list)) [5]
      by MIZ3_HOL_CONTEXT ["inc"; "sub"] (ASM_SIMP_TAC [CONJLIST_IMP_SUBLIST]),4,3;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (CONJLIST:(form)list->form) (Y:(form)list)) /\
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (Y:(form)list) --> (False:form)) [6]
      by MIZ3_HOL_BRANCHES ["inc"; "sub"] 1 (ASM_REWRITE_TAC []),4,3,5;
    ?(q:form).
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (False:form)) [7]
      by MIZ3_HOL_BRANCHES ["inc"; "sub"] 1 (EXISTS_TAC (parse_term "CONJLIST Y")),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["inc"; "sub"] 1 (MATCH_MP_TAC GL_imp_trans),4,3,7;
  (|-- :form->bool)
  ((CONJLIST:(form)list->form) (Y:(form)list) --> (False:form)) /\
  (Y:(form)list) SUBLIST (X:(form)list)
  ==> (|-- :form->bool)
      ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "inc sub"),2;
  ~(|-- :form->bool) (Not (CONJLIST:(form)list->form) (X:(form)list)) /\
  (Y:(form)list) SUBLIST (X:(form)list)
  ==> ~(|-- :form->bool)
       (Not (CONJLIST:(form)list->form) (Y:(form)list)) [9] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "|-- (CONJLIST Y --> False) /\\ Y SUBLIST X\n                ==> |-- (CONJLIST X --> False)")
  (fun th -> ASM_MESON_TAC [th; GL_not_def])),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSISTENT]),9;
|miz}));;

let CONSISTENT_CONS = Miz3_inline.prove
 (`!h t. CONSISTENT (CONS h t) <=> ~ |-- (Not h || Not (CONJLIST t))`,
  ("@binding:GL/completeness.ml:174:4:CONSISTENT_CONS:0", {miz|!(h:form) (t:(form)list).
    (CONSISTENT:(form)list->bool)
    ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) =
    ~(|-- :form->bool)
     (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [1]
proof
  let h be form;
  !(t:(form)list).
      (CONSISTENT:(form)list->bool)
      ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) =
      ~(|-- :form->bool)
       (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [2]
  proof
    let t be (form)list;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form)
    ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
    (h:form) && (CONJLIST:(form)list->form) (t:(form)list)) [3]
      by MATCH_ACCEPT_TAC CONJLIST_CONS;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
     Not ((h:form) && (CONJLIST:(form)list->form) (t:(form)list))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_not_subst),3;
    (|-- :form->bool)
    (Not ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) <->
     Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [5]
      from MATCH_ACCEPT_TAC GL_de_morgan_and_th;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
     Not ((h:form) && (CONJLIST:(form)list->form) (t:(form)list))) /\
    (|-- :form->bool)
    (Not ((h:form) && (CONJLIST:(form)list->form) (t:(form)list)) <->
     Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [6]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
    ?(q:form).
        (|-- :form->bool)
        (Not (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list)) <->
         (q:form)) /\
        (|-- :form->bool)
        ((q:form) <->
         Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (h && CONJLIST t)")),6;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) <->
     Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),7;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form)
         ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) =
    (|-- :form->bool)
    (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff),8;
    ~(|-- :form->bool)
     (Not (CONJLIST:(form)list->form)
          ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list))) =
    ~(|-- :form->bool)
     (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSISTENT]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let CONSISTENT_NC = Miz3_inline.prove
 (`!X p. MEM p X /\ MEM (Not p) X ==> ~CONSISTENT X`,
  ("@binding:GL/completeness.ml:182:4:CONSISTENT_NC:0", {miz|!(X:(form)list) (p:form).
    (MEM:form->(form)list->bool) (p:form) (X:(form)list) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list)
    ==> ~(CONSISTENT:(form)list->bool) (X:(form)list) [1]
proof
  !(p:form) (X:(form)list).
      (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list)
      ==> (MEM:form->(form)list->bool) (p:form) (X:(form)list)
      ==> ~(CONSISTENT:(form)list->bool) (X:(form)list) [2]
  proof
    let p be form;
    let X be (form)list;
    assume (MEM:form->(form)list->bool) (Not (p:form)) (X:(form)list) [3];
    assume (MEM:form->(form)list->bool) (p:form) (X:(form)list) [4];
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> (p:form)) /\
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> Not (p:form)) [5]
      by MIZ3_HOL_CONTEXT ["p"; "np"] (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),4,3;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (p:form) && Not (p:form)) [6]
      by MIZ3_HOL_BRANCHES ["p"; "np"] 1 (MATCH_MP_TAC GL_and_intro),4,3,5;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (p:form) && Not (p:form)) /\
    (|-- :form->bool) ((p:form) && Not (p:form) --> (False:form)) [7]
      by MIZ3_HOL_BRANCHES ["p"; "np"] 1 (REWRITE_TAC [GL_nc_th]),4,3,6;
    ?(q:form).
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (False:form)) [8]
      by MIZ3_HOL_BRANCHES ["p"; "np"] 1 (EXISTS_TAC (parse_term "p && Not p")),4,3,7;
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [9]
      by MIZ3_HOL_BRANCHES ["p"; "np"] 1 (MATCH_MP_TAC GL_imp_trans),4,3,8;
  qed
    by MIZ3_HOL_BRANCHES ["p"; "np"] 1 (REWRITE_TAC [CONSISTENT; GL_not_def]),4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!X p; p np"),2;
|miz}));;

let CONSISTENT_EM = Miz3_inline.prove
 (`!h t. CONSISTENT t
         ==> CONSISTENT (CONS h t) \/ CONSISTENT (CONS (Not h) t)`,
  ("@binding:GL/completeness.ml:189:4:CONSISTENT_EM:0", {miz|!(h:form) (t:(form)list).
    (CONSISTENT:(form)list->bool) (t:(form)list)
    ==> (CONSISTENT:(form)list->bool)
        ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) \/
        (CONSISTENT:(form)list->bool)
        ((CONS:form->(form)list->(form)list) (Not (h:form))
        (t:(form)list)) [1]
proof
  let h be form;
  let t be (form)list;
  (|-- :form->bool)
  ((False:form) --> Not (CONJLIST:(form)list->form) (t:(form)list)) [2]
    by MATCH_ACCEPT_TAC GL_ex_falso_th;
  (|-- :form->bool)
  (Not (h:form) && Not Not (h:form) -->
   (False:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),2;
  (|-- :form->bool)
  (Not (h:form) && Not Not (h:form) -->
   (False:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) /\
  (|-- :form->bool) (Not (h:form) && Not Not (h:form) --> (False:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_nc_th]),3;
  ?(q:form).
      (|-- :form->bool)
      (Not (h:form) && Not Not (h:form) -->
       (q:form) -->
       Not (CONJLIST:(form)list->form) (t:(form)list)) /\
      (|-- :form->bool) (Not (h:form) && Not Not (h:form) --> (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "False")),4;
  (|-- :form->bool)
  (Not (h:form) && Not Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_frege),5;
  (|-- :form->bool)
  (Not (h:form) -->
   Not Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),6;
  (|-- :form->bool)
  (Not Not (h:form) -->
   Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),7;
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [9]
    from MATCH_ACCEPT_TAC GL_axiom_addimp;
  (|-- :form->bool)
  (Not Not (h:form) -->
   Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) /\
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,9;
  (|-- :form->bool)
  (Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),10;
  (|-- :form->bool)
  (Not (h:form) -->
   Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),11;
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [13]
    from MATCH_ACCEPT_TAC GL_imp_refl_th;
  (|-- :form->bool)
  (Not Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),13;
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [15]
    from MATCH_ACCEPT_TAC GL_axiom_addimp;
  (|-- :form->bool)
  (Not Not (h:form) -->
   Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) /\
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),14,15;
  (|-- :form->bool)
  (Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),16;
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),17;
  (|-- :form->bool)
  (Not (h:form) -->
   Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) /\
  (|-- :form->bool)
  (Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [19]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),12,18;
  (|-- :form->bool)
  (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list) -->
   Not (CONJLIST:(form)list->form) (t:(form)list)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),19;
  ~(|-- :form->bool) (Not (CONJLIST:(form)list->form) (t:(form)list))
  ==> ~(|-- :form->bool)
       (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) \/
      ~(|-- :form->bool)
       (Not Not (h:form) ||
        Not (CONJLIST:(form)list->form) (t:(form)list)) [21] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "|-- ((Not h || Not CONJLIST t) --> (Not Not h || Not CONJLIST t)\n         --> (Not CONJLIST t))")
  (fun th -> MESON_TAC [th; GL_modusponens])),20;
  (CONSISTENT:(form)list->bool) (t:(form)list)
  ==> ~(|-- :form->bool)
       (Not (h:form) || Not (CONJLIST:(form)list->form) (t:(form)list)) \/
      ~(|-- :form->bool)
       (Not Not (h:form) ||
        Not (CONJLIST:(form)list->form) (t:(form)list)) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSISTENT]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSISTENT_CONS]),22;
|miz}));;

let FALSE_IMP_NOT_CONSISTENT = Miz3_inline.prove
 (`!X. MEM False X ==> ~ CONSISTENT X`,
  ("@binding:GL/completeness.ml:211:4:FALSE_IMP_NOT_CONSISTENT:0", {miz|!(X:(form)list).
    (MEM:form->(form)list->bool) (False:form) (X:(form)list)
    ==> ~(CONSISTENT:(form)list->bool) (X:(form)list) [1] by SIMP_TAC [CONSISTENT; FALSE_NOT_CONJLIST];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Maximal Consistent Sets.                                                  *)
(* See Boolos p.79 (pdf p.118).  D in the text is p here.                    *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_CONSISTENT = new_definition
  `MAXIMAL_CONSISTENT p X <=>
   CONSISTENT X /\ NOREPETITION X /\
   (!q. q SUBFORMULA p ==> MEM q X \/ MEM (Not q) X)`;;

let MAXIMAL_CONSISTENT_LEMMA = Miz3_inline.prove
 (`!p X A b. MAXIMAL_CONSISTENT p X /\
             (!q. MEM q A ==> MEM q X) /\
             b SUBFORMULA p /\
             |-- (CONJLIST A --> b)
             ==> MEM b X`,
  ("@binding:GL/completeness.ml:225:4:MAXIMAL_CONSISTENT_LEMMA:0", {miz|!(p:form) (X:(form)list) (A:(form)list) (b:form).
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (X:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (A:(form)list)
         ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list)) /\
    (b:form) SUBFORMULA (p:form) /\
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (A:(form)list) --> (b:form))
    ==> (MEM:form->(form)list->bool) (b:form) (X:(form)list) [1]
proof
  !(A:(form)list) (X:(form)list) (p:form) (b:form).
      (|-- :form->bool)
      ((CONJLIST:(form)list->form) (A:(form)list) --> (b:form))
      ==> (b:form) SUBFORMULA (p:form)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (A:(form)list)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (X:(form)list)
      ==> (MEM:form->(form)list->bool) (b:form) (X:(form)list) [2]
  proof
    let A X be (form)list;
    let p b be form;
    assume (|-- :form->bool)
           ((CONJLIST:(form)list->form) (A:(form)list) --> (b:form)) [3];
    assume (b:form) SUBFORMULA (p:form) [4];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (A:(form)list)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) [5];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (X:(form)list) [6];
    ~(MEM:form->(form)list->bool) (b:form) (X:(form)list) ==> (F:bool) [7]
    proof
      assume ~(MEM:form->(form)list->bool) (b:form) (X:(form)list) [8];
      (MEM:form->(form)list->bool) (Not (b:form)) (X:(form)list) [9]
        by MIZ3_HOL_CONTEXT ["mconst"; "subl"; "b"; "Ab"; ""] (ASM_MESON_TAC [MAXIMAL_CONSISTENT]),6,5,4,3,8;
      (MEM:form->(form)list->bool) (Not (b:form)) (X:(form)list)
      ==> (F:bool) [10]
      proof
        assume (MEM:form->(form)list->bool) (Not (b:form))
               (X:(form)list) [11];
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (b:form)) [12]
          by MIZ3_HOL_CONTEXT ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] (ASM_MESON_TAC [CONJLIST_MONO; GL_imp_trans]),6,5,4,3,8,11;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> Not (b:form)) [13]
          by MIZ3_HOL_CONTEXT ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] (ASM_MESON_TAC [CONJLIST_IMP_MEM]),6,5,4,3,8,11;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> (b:form)) /\
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) --> Not (b:form)) [14]
          by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] 2 (CONJ_TAC),6,5,4,3,8,11,12,13;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (b:form) && Not (b:form)) [15]
          by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] 1 (MATCH_MP_TAC GL_and_intro),6,5,4,3,8,11,14;
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (b:form) && Not (b:form))
        ==> (F:bool) [16]
        proof
          assume (|-- :form->bool)
                 ((CONJLIST:(form)list->form) (X:(form)list) -->
                  (b:form) && Not (b:form)) [17];
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form)) [18]
            by MIZ3_HOL_CONTEXT ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"] (ASM_MESON_TAC [GL_imp_trans; GL_nc_th]),6,5,4,3,8,11,17;
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) --> (False:form))
          ==> (F:bool) [19]
          proof
            assume (|-- :form->bool)
                   ((CONJLIST:(form)list->form) (X:(form)list) -->
                   (False:form)) [20];
            ~(CONSISTENT:(form)list->bool) (X:(form)list) [21]
              by MIZ3_HOL_CONTEXT ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"; "rmk3"] (ASM_REWRITE_TAC [CONSISTENT; GL_not_def]),6,5,4,3,8,11,17,20;
            (F:bool) [22]
              by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"; "rmk3"] 1 (SUBGOAL_THEN (parse_term "~ CONSISTENT X")
  (fun th -> ASM_MESON_TAC [th; MAXIMAL_CONSISTENT])),6,5,4,3,8,11,17,20,21;
          qed
            by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"; "rmk3"] 1 (ALL_TAC),6,5,4,3,8,11,17,20,22;
          (F:bool) [23]
            by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"] 2 (CLAIM_TAC "rmk3" (parse_term "|-- (CONJLIST X --> False)")),6,5,4,3,8,11,17,18,19;
        qed
          by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"; "rmk2"] 1 (ALL_TAC),6,5,4,3,8,11,17,23;
        (F:bool) [24]
          by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] 2 (CLAIM_TAC "rmk2" (parse_term "|-- (CONJLIST X --> b && Not b)")),6,5,4,3,8,11,15,16;
      qed
        by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""; "rmk"] 1 (ALL_TAC),6,5,4,3,8,11,24;
    qed
      by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"; ""] 2 (CLAIM_TAC "rmk" (parse_term "MEM (Not b) X")),6,5,4,3,8,9,10;
  qed
    by MIZ3_HOL_BRANCHES ["mconst"; "subl"; "b"; "Ab"] 1 (REFUTE_THEN ASSUME_TAC),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!p X A b; mconst subl b Ab"),2;
|miz}));;

let MAXIMAL_CONSISTENT_MEM_NOT = Miz3_inline.prove
 (`!X p q. MAXIMAL_CONSISTENT p X /\ q SUBFORMULA p
           ==> (MEM (Not q) X <=> ~ MEM q X)`,
  ("@binding:GL/completeness.ml:245:4:MAXIMAL_CONSISTENT_MEM_NOT:0", {miz|!(X:(form)list) (p:form) (q:form).
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (X:(form)list) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list) =
        ~(MEM:form->(form)list->bool) (q:form) (X:(form)list) [1]
proof
  !(X:(form)list) (p:form) (q:form).
      ((CONSISTENT:(form)list->bool) (X:(form)list) /\
       (NOREPETITION:(form)list->bool) (X:(form)list) /\
       (!(q:form).
            (q:form) SUBFORMULA (p:form)
            ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                (MEM:form->(form)list->bool) (Not (q:form))
                (X:(form)list))) /\
      (q:form) SUBFORMULA (p:form)
      ==> (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list) =
          ~(MEM:form->(form)list->bool) (q:form) (X:(form)list) [2]
    by MESON_TAC [CONSISTENT_NC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT]),2;
|miz}));;

let MAXIMAL_CONSISTENT_MEM_CASES = Miz3_inline.prove
 (`!X p q. MAXIMAL_CONSISTENT p X /\ q SUBFORMULA p
           ==> (MEM q X \/ MEM (Not q) X)`,
  ("@binding:GL/completeness.ml:250:4:MAXIMAL_CONSISTENT_MEM_CASES:0", {miz|!(X:(form)list) (p:form) (q:form).
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (X:(form)list) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
        (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list) [1]
proof
  !(X:(form)list) (p:form) (q:form).
      ((CONSISTENT:(form)list->bool) (X:(form)list) /\
       (NOREPETITION:(form)list->bool) (X:(form)list) /\
       (!(q:form).
            (q:form) SUBFORMULA (p:form)
            ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                (MEM:form->(form)list->bool) (Not (q:form))
                (X:(form)list))) /\
      (q:form) SUBFORMULA (p:form)
      ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
          (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list) [2]
    by MESON_TAC [CONSISTENT_NC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT]),2;
|miz}));;

let MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE = Miz3_inline.prove
 (`!p w q. MAXIMAL_CONSISTENT p w /\ q SUBFORMULA p
           ==> (MEM q w <=> |-- (CONJLIST w --> q))`,
  ("@binding:GL/completeness.ml:255:4:MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE:0", {miz|!(p:form) (w:(form)list) (q:form).
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (w:(form)list) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [1]
proof
  !(p:form) (q:form) (w:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w:(form)list) /\
      (q:form) SUBFORMULA (p:form)
      ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [2]
  proof
    let p q be form;
    let w be (form)list;
    (q:form) SUBFORMULA (p:form)
    ==> (NOREPETITION:(form)list->bool) (w:(form)list) /\
        (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (w:(form)list))
    ==> ~(|-- :form->bool)
         (Not (CONJLIST:(form)list->form) (w:(form)list))
    ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [3]
    proof
      assume (q:form) SUBFORMULA (p:form) [4];
      assume (NOREPETITION:(form)list->bool) (w:(form)list) /\
             (!(q:form).
                  (q:form) SUBFORMULA (p:form)
                  ==> (MEM:form->(form)list->bool) (q:form)
                      (w:(form)list) \/
                      (MEM:form->(form)list->bool) (Not (q:form))
                      (w:(form)list)) [5];
      assume ~(|-- :form->bool)
              (Not (CONJLIST:(form)list->form) (w:(form)list)) [6];
      (MEM:form->(form)list->bool) (q:form) (w:(form)list)
      ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [7]
      proof
        assume (MEM:form->(form)list->bool) (q:form) (w:(form)list) [8];
      qed
        by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"] (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),6,5,4,8;
      ~(MEM:form->(form)list->bool) (q:form) (w:(form)list)
      ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [9]
      proof
        assume ~(MEM:form->(form)list->bool) (q:form) (w:(form)list) [10];
        (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) [11]
          by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"] (ASM_MESON_TAC []),6,5,4,10;
        (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list)
        ==> ~(|-- :form->bool)
             ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [12]
        proof
          assume (MEM:form->(form)list->bool) (Not (q:form))
                 (w:(form)list) [13];
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form))
          ==> (F:bool) [14]
          proof
            assume (|-- :form->bool)
                   ((CONJLIST:(form)list->form) (w:(form)list) -->
                    (q:form)) [15];
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (q:form) && Not (q:form)) [16]
              by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"; "nq"; "deriv"] (ASM_SIMP_TAC [GL_and_intro; CONJLIST_IMP_MEM]),6,5,4,10,13,15;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (q:form) && Not (q:form)) /\
            (|-- :form->bool)
            ((q:form) && Not (q:form) --> (False:form)) [17]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (REWRITE_TAC [GL_nc_th]),6,5,4,10,13,15,16;
            ?(q:form).
                (|-- :form->bool)
                ((CONJLIST:(form)list->form) (w:(form)list) -->
                 (q:form)) /\
                (|-- :form->bool) ((q:form) --> (False:form)) [18]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (EXISTS_TAC (parse_term "q && Not q")),6,5,4,10,13,15,17;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (False:form)) [19]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (MATCH_MP_TAC GL_imp_trans),6,5,4,10,13,15,18;
            (|-- :form->bool)
            (Not (CONJLIST:(form)list->form) (w:(form)list)) [20]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (REWRITE_TAC [GL_not_def]),6,5,4,10,13,15,19;
          qed by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (SUBGOAL_THEN (parse_term "|-- (Not (CONJLIST w))")
  (fun th -> ASM_MESON_TAC [th])),6,5,4,10,13,15,20;
        qed
          by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"] 1 (INTRO_TAC "deriv"),6,5,4,10,13,14;
        ~(|-- :form->bool)
         ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [21]
          by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"] 2 (CLAIM_TAC "nq" (parse_term "MEM (Not q) w")),6,5,4,10,11,12;
      qed
        by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"] 1 (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),6,5,4,10,21;
    qed
      by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"] 2 (LABEL_ASM_CASES_TAC "q" (parse_term "MEM (q:form) w")),6,5,4,7,9;
    (~(|-- :form->bool)
      (Not (CONJLIST:(form)list->form) (w:(form)list)) /\
     (NOREPETITION:(form)list->bool) (w:(form)list) /\
     (!(q:form).
          (q:form) SUBFORMULA (p:form)
          ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) \/
              (MEM:form->(form)list->bool) (Not (q:form))
              (w:(form)list))) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> (q:form)) [22]
      by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "(w em) sub"),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT; CONSISTENT]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MAXIMAL_CONSISTENT_SUBFORMULA_MEM_NEG_EQ_DERIVABLE = Miz3_inline.prove
 (`!p w q. MAXIMAL_CONSISTENT p w /\ q SUBFORMULA p
           ==> (MEM (Not q) w <=> |-- (CONJLIST w --> Not q))`,
  ("@binding:GL/completeness.ml:267:4:MAXIMAL_CONSISTENT_SUBFORMULA_MEM_NEG_EQ_DERIVABLE:0", {miz|!(p:form) (w:(form)list) (q:form).
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (w:(form)list) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [1]
proof
  !(p:form) (q:form) (w:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w:(form)list) /\
      (q:form) SUBFORMULA (p:form)
      ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [2]
  proof
    let p q be form;
    let w be (form)list;
    (q:form) SUBFORMULA (p:form)
    ==> (NOREPETITION:(form)list->bool) (w:(form)list) /\
        (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (w:(form)list))
    ==> ~(|-- :form->bool)
         (Not (CONJLIST:(form)list->form) (w:(form)list))
    ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [3]
    proof
      assume (q:form) SUBFORMULA (p:form) [4];
      assume (NOREPETITION:(form)list->bool) (w:(form)list) /\
             (!(q:form).
                  (q:form) SUBFORMULA (p:form)
                  ==> (MEM:form->(form)list->bool) (q:form)
                      (w:(form)list) \/
                      (MEM:form->(form)list->bool) (Not (q:form))
                      (w:(form)list)) [5];
      assume ~(|-- :form->bool)
              (Not (CONJLIST:(form)list->form) (w:(form)list)) [6];
      (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list)
      ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [7]
      proof
        assume (MEM:form->(form)list->bool) (Not (q:form))
               (w:(form)list) [8];
      qed
        by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"] (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),6,5,4,8;
      ~(MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list)
      ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [9]
      proof
        assume ~(MEM:form->(form)list->bool) (Not (q:form))
                (w:(form)list) [10];
        (MEM:form->(form)list->bool) (q:form) (w:(form)list) [11]
          by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"] (ASM_MESON_TAC []),6,5,4,10;
        (MEM:form->(form)list->bool) (q:form) (w:(form)list)
        ==> ~(|-- :form->bool)
             ((CONJLIST:(form)list->form) (w:(form)list) -->
              Not (q:form)) [12]
        proof
          assume (MEM:form->(form)list->bool) (q:form) (w:(form)list) [13];
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form))
          ==> (F:bool) [14]
          proof
            assume (|-- :form->bool)
                   ((CONJLIST:(form)list->form) (w:(form)list) -->
                    Not (q:form)) [15];
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (q:form) && Not (q:form)) [16]
              by MIZ3_HOL_CONTEXT ["w"; "em"; "sub"; "q"; "nq"; "deriv"] (ASM_SIMP_TAC [GL_and_intro; CONJLIST_IMP_MEM]),6,5,4,10,13,15;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (q:form) && Not (q:form)) /\
            (|-- :form->bool)
            ((q:form) && Not (q:form) --> (False:form)) [17]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (REWRITE_TAC [GL_nc_th]),6,5,4,10,13,15,16;
            ?(q:form).
                (|-- :form->bool)
                ((CONJLIST:(form)list->form) (w:(form)list) -->
                 (q:form)) /\
                (|-- :form->bool) ((q:form) --> (False:form)) [18]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (EXISTS_TAC (parse_term "q && Not q")),6,5,4,10,13,15,17;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (w:(form)list) -->
             (False:form)) [19]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (MATCH_MP_TAC GL_imp_trans),6,5,4,10,13,15,18;
            (|-- :form->bool)
            (Not (CONJLIST:(form)list->form) (w:(form)list)) [20]
              by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (REWRITE_TAC [GL_not_def]),6,5,4,10,13,15,19;
          qed by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"; "deriv"] 1 (SUBGOAL_THEN (parse_term "|-- (Not (CONJLIST w))")
  (fun th -> ASM_MESON_TAC [th])),6,5,4,10,13,15,20;
        qed
          by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"; "nq"] 1 (INTRO_TAC "deriv"),6,5,4,10,13,14;
        ~(|-- :form->bool)
         ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [21]
          by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"] 2 (CLAIM_TAC "nq" (parse_term "MEM (q:form) w")),6,5,4,10,11,12;
      qed
        by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"; "q"] 1 (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),6,5,4,10,21;
    qed
      by MIZ3_HOL_BRANCHES ["w"; "em"; "sub"] 2 (LABEL_ASM_CASES_TAC "q" (parse_term "MEM (Not q) w")),6,5,4,7,9;
    (~(|-- :form->bool)
      (Not (CONJLIST:(form)list->form) (w:(form)list)) /\
     (NOREPETITION:(form)list->bool) (w:(form)list) /\
     (!(q:form).
          (q:form) SUBFORMULA (p:form)
          ==> (MEM:form->(form)list->bool) (q:form) (w:(form)list) \/
              (MEM:form->(form)list->bool) (Not (q:form))
              (w:(form)list))) /\
    (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (Not (q:form)) (w:(form)list) =
        (|-- :form->bool)
        ((CONJLIST:(form)list->form) (w:(form)list) --> Not (q:form)) [22]
      by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "(w em) sub"),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT; CONSISTENT]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subsentences.                                                             *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("SUBSENTENCE",get_infix_status "SUBFORMULA");;

let SUBSENTENCE_RULES,SUBSENTENCE_INDUCT,SUBSENTENCE_CASES =
  new_inductive_definition
  `(!p q. p SUBFORMULA q ==> p SUBSENTENCE q) /\
   (!p q. p SUBFORMULA q ==> Not p SUBSENTENCE q)`;;

let GL_STANDARD_FRAME = new_definition
  `GL_STANDARD_FRAME p (W,R) <=>
   W = {w | MAXIMAL_CONSISTENT p w /\
            (!q. MEM q w ==> q SUBSENTENCE p)} /\
   ITF (W,R) /\
   (!q w. Box q SUBFORMULA p /\ w IN W
          ==> (MEM (Box q) w <=> !x. R w x ==> MEM q x))`;;

let SUBFORMULA_IMP_SUBSENTENCE = Miz3_inline.prove
 (`!p q. p SUBFORMULA q ==> p SUBSENTENCE q`,
  ("@binding:GL/completeness.ml:298:4:SUBFORMULA_IMP_SUBSENTENCE:0", {miz|!(p:form) (q:form).
    (p:form) SUBFORMULA (q:form) ==> (p:form) SUBSENTENCE (q:form) [1] by REWRITE_TAC [SUBSENTENCE_RULES];
|miz}));;

let SUBFORMULA_IMP_NEG_SUBSENTENCE = Miz3_inline.prove
 (`!p q. p SUBFORMULA q ==> Not p SUBSENTENCE q`,
  ("@binding:GL/completeness.ml:302:4:SUBFORMULA_IMP_NEG_SUBSENTENCE:0", {miz|!(p:form) (q:form).
    (p:form) SUBFORMULA (q:form) ==> Not (p:form) SUBSENTENCE (q:form) [1] by REWRITE_TAC [SUBSENTENCE_RULES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Standard model.                                                           *)
(* ------------------------------------------------------------------------- *)

let GL_STANDARD_MODEL = new_definition
  `GL_STANDARD_MODEL p (W,R) V <=>
   GL_STANDARD_FRAME p (W,R) /\
   (!a w. w IN W ==> (V a w <=> MEM (Atom a) w /\ Atom a SUBFORMULA p))`;;

(* ------------------------------------------------------------------------- *)
(* Truth Lemma.                                                              *)
(* ------------------------------------------------------------------------- *)

let GL_truth_lemma = Miz3_inline.prove
 (`!W R p V q.
     ~ |-- p /\
     GL_STANDARD_MODEL p (W,R) V /\
     q SUBFORMULA p
     ==> !w. w IN W ==> (MEM q w <=> holds (W,R) V q w)`,
  ("@binding:GL/completeness.ml:319:4:GL_truth_lemma:0", {miz|!W R p V q.
    ~(|-- p :bool) /\ GL_STANDARD_MODEL p (W,R) V /\ q SUBFORMULA p
    ==> (!w. w IN W ==> MEM q w = holds (W,R) V q w) [1]
proof
  !p q W R V.
      ~(|-- p :bool) /\ GL_STANDARD_MODEL p (W,R) V /\ q SUBFORMULA p
      ==> (!w. w IN W ==> MEM q w = holds (W,R) V q w) [2]
  proof
    let p q be form;
    let W be (form)list->bool;
    let R be (form)list->(form)list->bool;
    let V be (char)list->(form)list->bool;
    q SUBFORMULA p
    ==> (!a w. w IN W ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p))
    ==> (!q w.
    Box q SUBFORMULA p /\ w IN W
    ==> MEM (Box q) w = (!x. R w x ==> MEM q x))
    ==> ITF (W,R)
    ==> W =
    {w | MAXIMAL_CONSISTENT p w /\
    (!q.
        MEM q w
        ==> q SUBFORMULA p \/ (?p'. q = Not p' /\ p' SUBFORMULA p))}
    ==> ~(|-- p :bool)
    ==> (!w. w IN W ==> MEM q w = holds (W,R) V q w) [3]
    proof
      assume q SUBFORMULA p [4];
      assume !a w.
                 w IN W
                 ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p) [5];
      assume !q w.
                 Box q SUBFORMULA p /\ w IN W
                 ==> MEM (Box q) w = (!x. R w x ==> MEM q x) [6];
      assume ITF (W,R) [7];
      assume W =
             {w | MAXIMAL_CONSISTENT p w /\
                  (!q.
                       MEM q w
                       ==> q SUBFORMULA p \/
                           (?p'. q = Not p' /\ p' SUBFORMULA p))} [8];
      assume ~(|-- p :bool) [9];
      q SUBFORMULA p
      ==> (!a w.
               w IN
               {w | MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))}
               ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p))
      ==> (!q w.
               Box q SUBFORMULA p /\
               w IN
               {w | MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))}
               ==> MEM (Box q) w = (!x. R w x ==> MEM q x))
      ==> ITF
          ({w | MAXIMAL_CONSISTENT p w /\
                (!q.
                     MEM q w
                     ==> q SUBFORMULA p \/
                         (?p'. q = Not p' /\ p' SUBFORMULA p))},
           R)
      ==> (!w.
               w IN
               {w | MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))}
               ==> MEM q w =
                   holds
                   ({w | MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))},
                    R)
                   V
                   q
                   w) [10]
      proof
        assume q SUBFORMULA p [11];
        assume !a w.
                   w IN
                   {w | MAXIMAL_CONSISTENT p w /\
                        (!q.
                             MEM q w
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))}
                   ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p) [12];
        assume !q w.
                   Box q SUBFORMULA p /\
                   w IN
                   {w | MAXIMAL_CONSISTENT p w /\
                        (!q.
                             MEM q w
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))}
                   ==> MEM (Box q) w = (!x. R w x ==> MEM q x) [13];
        assume ITF
               ({w | MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))},
                R) [14];
        (!q w.
             Box q SUBFORMULA p /\
             MAXIMAL_CONSISTENT p w /\
             (!q.
                  MEM q w
                  ==> q SUBFORMULA p \/
                      (?p'. q = Not p' /\ p' SUBFORMULA p))
             ==> MEM (Box q) w = (!x. R w x ==> MEM q x))
        ==> q SUBFORMULA p
        ==> (!w.
                 MAXIMAL_CONSISTENT p w /\
                 (!q.
                      MEM q w
                      ==> q SUBFORMULA p \/
                          (?p'. q = Not p' /\ p' SUBFORMULA p))
                 ==> MEM q w =
                     holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w) [15]
        proof
          assume !q w.
                     Box q SUBFORMULA p /\
                     MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> MEM (Box q) w = (!x. R w x ==> MEM q x) [16];
          (!a w.
               MAXIMAL_CONSISTENT p w /\
               (!q.
                    MEM q w
                    ==> q SUBFORMULA p \/
                        (?p'. q = Not p' /\ p' SUBFORMULA p))
               ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p))
          ==> q SUBFORMULA p
          ==> (!w.
                   MAXIMAL_CONSISTENT p w /\
                   (!q.
                        MEM q w
                        ==> q SUBFORMULA p \/
                            (?p'. q = Not p' /\ p' SUBFORMULA p))
                   ==> MEM q w =
                       holds
                       ({w | MAXIMAL_CONSISTENT p w /\
                             (!q.
                                  MEM q w
                                  ==> q SUBFORMULA p \/
                                      (?p'.
                                           q = Not p' /\
                                           p' SUBFORMULA p))},
                        R)
                       V
                       q
                       w) [17]
          proof
            assume !a w.
                       MAXIMAL_CONSISTENT p w /\
                       (!q.
                            MEM q w
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))
                       ==> V a w =
                           (MEM (Atom a) w /\ Atom a SUBFORMULA p) [18];
            !w.
                MAXIMAL_CONSISTENT p w /\
                (!q.
                     MEM q w
                     ==> q SUBFORMULA p \/
                         (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> False SUBFORMULA p
                ==> ~MEM False w [19]
            proof
              let w be (form)list;
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [20];
              assume False SUBFORMULA p [21];
              (!q.
                   MEM q w
                   ==> q SUBFORMULA p \/
                       (?p'. q = Not p' /\ p' SUBFORMULA p))
              ==> CONSISTENT w /\
                  NOREPETITION w /\
                  (!q. q SUBFORMULA p ==> MEM q w \/ MEM (Not q) w)
              ==> ~MEM False w [22]
              proof
                assume !q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p) [23];
                assume CONSISTENT w /\
                       NOREPETITION w /\
                       (!q.
                            q SUBFORMULA p ==> MEM q w \/ MEM (Not q) w) [24];
              qed
                by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "cons"; "memq"] (ASM_MESON_TAC [FALSE_IMP_NOT_CONSISTENT]),9,14,16,18,21,20,24,23;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"] 1 (HYP_TAC "w -> cons memq" (REWRITE_RULE [MAXIMAL_CONSISTENT])),9,14,16,18,21,20,22;
            False SUBFORMULA p
            ==> (!w.
                     MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> ~MEM False w) [25]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (INTRO_TAC "sub; !w; w"),9,14,16,18,19;
            !w.
                (!q.
                     MEM q w
                     ==> q SUBFORMULA p \/
                         (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> (!q. q SUBFORMULA p ==> MEM q w \/ MEM (Not q) w)
                ==> NOREPETITION w
                ==> CONSISTENT w
                ==> True SUBFORMULA p
                ==> MEM True w [26]
            proof
              let w be (form)list;
              assume !q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p) [27];
              assume !q. q SUBFORMULA p ==> MEM q w \/ MEM (Not q) w [28];
              assume NOREPETITION w [29];
              assume CONSISTENT w [30];
              assume True SUBFORMULA p [31];
              MEM True w ==> MEM True w [32]
              proof
                assume MEM True w [33];
              qed by ACCEPT_TAC,33;
              MEM (Not True) w ==> MEM True w [34]
              proof
                assume MEM (Not True) w [35];
                |-- (Not True <-> False) [36]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] (MATCH_ACCEPT_TAC GL_not_true_th),9,14,16,18,31,29,27,35;
                |-- (Not True --> False) [37]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (MATCH_MP_TAC GL_iff_imp1),9,14,16,18,31,29,27,35,36;
                |-- (CONJLIST w --> Not True) /\
                |-- (Not True --> False) [38]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),9,14,16,18,31,29,27,35,37;
                ?q. |-- (CONJLIST w --> q) /\ |-- (q --> False) [39]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (EXISTS_TAC (parse_term "Not True")),9,14,16,18,31,29,27,35,38;
                |-- (CONJLIST w --> False) [40]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (MATCH_MP_TAC GL_imp_trans),9,14,16,18,31,29,27,35,39;
                |-- (Not CONJLIST w) [41]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (REWRITE_TAC [GL_not_def]),9,14,16,18,31,29,27,35,40;
                CONSISTENT w ==> F [42]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "norep"; "subf"; "nt"] 1 (REWRITE_TAC [CONSISTENT]),9,14,16,18,31,29,27,35,41;
                F [43]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "cons"; "norep"; "subf"; "nt"] 1 (REMOVE_THEN "cons" MP_TAC),9,14,16,18,31,30,29,27,35,42;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "cons"; "norep"; "subf"; "nt"] 1 (REFUTE_THEN (K ALL_TAC)),9,14,16,18,31,30,29,27,35,43;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "p"; "cons"; "norep"; "mem"; "subf"] 2 (HYP_TAC "mem: t | nt" (C MATCH_MP (ASSUME (parse_term "True SUBFORMULA p")))),9,14,16,18,31,30,29,28,27,32,34;
            True SUBFORMULA p
            ==> (!w.
                     (CONSISTENT w /\
                      NOREPETITION w /\
                      (!q. q SUBFORMULA p ==> MEM q w \/ MEM (Not q) w)) /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> MEM True w) [44]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (INTRO_TAC "p; !w; (cons (norep mem)) subf"),9,14,16,18,26;
            True SUBFORMULA p
            ==> (!w.
                     MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> MEM True w) [45]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT]),9,14,16,18,44;
            !a.
                Atom a SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (Atom a) w = V a w) [46]
              by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"] (ASM_SIMP_TAC []),9,14,16,18;
            !q w.
                MAXIMAL_CONSISTENT p w /\
                (!q.
                     MEM q w
                     ==> q SUBFORMULA p \/
                         (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> Not q SUBFORMULA p
                ==> (q SUBFORMULA p
                     ==> (!w.
                              MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))
                              ==> MEM q w =
                                  holds
                                  ({w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))},
                                   R)
                                  V
                                  q
                                  w))
                ==> MEM (Not q) w =
                    ~holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w [47]
            proof
              let q be form;
              let w be (form)list;
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [48];
              assume Not q SUBFORMULA p [49];
              assume q SUBFORMULA p
                     ==> (!w.
                              MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))
                              ==> MEM q w =
                                  holds
                                  ({w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))},
                                   R)
                                  V
                                  q
                                  w) [50];
              q SUBFORMULA p [51]
                by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"] (ASM_MESON_TAC [SUBFORMULA_TRANS; SUBFORMULA_INVERSION; SUBFORMULA_REFL]),9,14,16,18,49,48;
              (!w.
                   MAXIMAL_CONSISTENT p w /\
                   (!q.
                        MEM q w
                        ==> q SUBFORMULA p \/
                            (?p'. q = Not p' /\ p' SUBFORMULA p))
                   ==> MEM q w =
                       holds
                       ({w | MAXIMAL_CONSISTENT p w /\
                             (!q.
                                  MEM q w
                                  ==> q SUBFORMULA p \/
                                      (?p'.
                                           q = Not p' /\
                                           p' SUBFORMULA p))},
                        R)
                       V
                       q
                       w)
              ==> q SUBFORMULA p
              ==> MEM (Not q) w =
                  ~holds
                   ({w | MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))},
                    R)
                   V
                   q
                   w [52]
              proof
                assume !w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM q w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               q
                               w [53];
                assume q SUBFORMULA p [54];
                MEM (Not q) w
                ==> ~holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w [55]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "q"] (HYP MESON_TAC "w sub1 q" [MAXIMAL_CONSISTENT_MEM_NOT]),9,14,16,18,49,48,54,53;
                MEM q w =
                holds
                ({w | MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))},
                 R)
                V
                q
                w
                ==> ~holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w
                ==> MEM (Not q) w [56]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_NOT]),9,14,16,18,49,48,54;
                (MAXIMAL_CONSISTENT p w /\
                 (!q.
                      MEM q w
                      ==> q SUBFORMULA p \/
                          (?p'. q = Not p' /\ p' SUBFORMULA p))
                 ==> MEM q w =
                     holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w)
                ==> ~holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w
                ==> MEM (Not q) w [57]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"] 2 (ANTS_TAC),9,14,16,18,49,48,54,48,56;
                ~holds
                 ({w | MAXIMAL_CONSISTENT p w /\
                       (!q.
                            MEM q w
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))},
                  R)
                 V
                 q
                 w
                ==> MEM (Not q) w [58]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "q"] 1 (REMOVE_THEN "q" ((o) MP_TAC (SPEC (parse_term "w: form list")))),9,14,16,18,49,48,54,53,57;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "q"] 2 (EQ_TAC),9,14,16,18,49,48,54,53,55,58;
              q SUBFORMULA p /\
              (!w.
                   MAXIMAL_CONSISTENT p w /\
                   (!q.
                        MEM q w
                        ==> q SUBFORMULA p \/
                            (?p'. q = Not p' /\ p' SUBFORMULA p))
                   ==> MEM q w =
                       holds
                       ({w | MAXIMAL_CONSISTENT p w /\
                             (!q.
                                  MEM q w
                                  ==> q SUBFORMULA p \/
                                      (?p'.
                                           q = Not p' /\
                                           p' SUBFORMULA p))},
                        R)
                       V
                       q
                       w)
              ==> MEM (Not q) w =
                  ~holds
                   ({w | MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))},
                    R)
                   V
                   q
                   w [59]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"] 1 (INTRO_TAC "sub1 q"),9,14,16,18,49,48,52;
              q SUBFORMULA p /\
              (q SUBFORMULA p /\
               (!w.
                    MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))
                    ==> MEM q w =
                        holds
                        ({w | MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))},
                         R)
                        V
                        q
                        w)
               ==> MEM (Not q) w =
                   ~holds
                    ({w | MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))},
                     R)
                    V
                    q
                    w) [60]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"] 2 (CONJ_TAC),9,14,16,18,49,48,51,59;
              (q SUBFORMULA p
               ==> (!w.
                        MAXIMAL_CONSISTENT p w /\
                        (!q.
                             MEM q w
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))
                        ==> MEM q w =
                            holds
                            ({w | MAXIMAL_CONSISTENT p w /\
                                  (!q.
                                       MEM q w
                                       ==> q SUBFORMULA p \/
                                           (?p'.
                                                q = Not p' /\
                                                p' SUBFORMULA p))},
                             R)
                            V
                            q
                            w))
              ==> MEM (Not q) w =
                  ~holds
                   ({w | MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))},
                    R)
                   V
                   q
                   w [61]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))),9,14,16,18,49,48,60;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "q"; "sub"; "w"] 1 (REMOVE_THEN "q" MP_TAC),9,14,16,18,50,49,48,61;
            !a.
                (a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a
                              w))
                ==> Not a SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (Not a) w =
                             ~holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a
                              w) [62]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (INTRO_TAC "![q/a]; q; sub; !w; w"),9,14,16,18,47;
            !q1 q2 w.
                (!q.
                     q SUBFORMULA p
                     ==> MEM q w = |-- (CONJLIST w --> q))
                ==> q2 SUBFORMULA p
                ==> q1 SUBFORMULA p
                ==> MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> q1 && q2 SUBFORMULA p
                ==> MEM (q1 && q2) w = (MEM q1 w /\ MEM q2 w) [63]
            proof
              let q1 q2 be form;
              let w be (form)list;
              assume !q.
                         q SUBFORMULA p
                         ==> MEM q w = |-- (CONJLIST w --> q) [64];
              assume q2 SUBFORMULA p [65];
              assume q1 SUBFORMULA p [66];
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [67];
              assume q1 && q2 SUBFORMULA p [68];
              |-- (CONJLIST w --> q1 && q2) =
              (|-- (CONJLIST w --> q1) /\ |-- (CONJLIST w --> q2)) [69] by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] (ASM_MESON_TAC
  [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE;
  GL_and_intro;
  GL_and_left_th;
  GL_and_right_th;
  GL_imp_trans]),9,14,16,18,68,67,66,65,64;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] 1 (ASM_SIMP_TAC []),9,14,16,18,68,67,66,65,64,69;
            !a0 a1.
                (a0 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a0 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w)) /\
                (a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a1 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w))
                ==> a0 && a1 SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (a0 && a1) w =
                             (holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w /\
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) [70] by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (TRY
  (thenl_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (INTRO_TAC
                                            "![q1] [q2]; q1 q2; sub; !w; w")
                                         (REMOVE_THEN "q1" MP_TAC))
                                      (MATCH_MP_TAC
                                         (MESON []
                                            (parse_term
                                               "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                                   CONJ_TAC)
                                [ASM_MESON_TAC
                                   [SUBFORMULA_TRANS;
                                   SUBFORMULA_INVERSION;
                                   SUBFORMULA_REFL];
                                then_ (INTRO_TAC "sub1 +")
                                  (DISCH_THEN
                                     ((o) MP_TAC
                                        (SPEC (parse_term "w:form list"))))])
                             (REMOVE_THEN "q2" MP_TAC))
                          (MATCH_MP_TAC
                             (MESON []
                                (parse_term
                                   "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                       CONJ_TAC)
                    [ASM_MESON_TAC
                       [SUBFORMULA_TRANS;
                       SUBFORMULA_INVERSION;
                       SUBFORMULA_REFL];
                    then_ (INTRO_TAC "sub2 +")
                      (DISCH_THEN
                         ((o) MP_TAC (SPEC (parse_term "w:form list"))))])
                 (HYP REWRITE_TAC "w" [])) (DISCH_THEN ((o) SUBST1_TAC GSYM)))
           (DISCH_THEN ((o) SUBST1_TAC GSYM)))
        (CLAIM_TAC "rmk"
           (parse_term
              "!q. q SUBFORMULA p ==> (MEM q w <=> |-- (CONJLIST w --> q))")))
     [ASM_MESON_TAC [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE];
     ALL_TAC])),9,14,16,18,63;
            !q1 q2 w.
                (!q.
                     q SUBFORMULA p
                     ==> MEM q w = |-- (CONJLIST w --> q))
                ==> q2 SUBFORMULA p
                ==> q1 SUBFORMULA p
                ==> MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> q1 || q2 SUBFORMULA p
                ==> MEM (q1 || q2) w = (MEM q1 w \/ MEM q2 w) [71]
            proof
              let q1 q2 be form;
              let w be (form)list;
              assume !q.
                         q SUBFORMULA p
                         ==> MEM q w = |-- (CONJLIST w --> q) [72];
              assume q2 SUBFORMULA p [73];
              assume q1 SUBFORMULA p [74];
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [75];
              assume q1 || q2 SUBFORMULA p [76];
              MEM (q1 || q2) w ==> MEM q1 w \/ MEM q2 w [77]
              proof
                assume MEM (q1 || q2) w [78];
                |-- (CONJLIST w --> q1 || q2) [79]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"] (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),9,14,16,18,76,75,74,73,72,78;
                |-- (CONJLIST w --> q1 || q2) ==> MEM q1 w \/ MEM q2 w [80]
                proof
                  assume |-- (CONJLIST w --> q1 || q2) [81];
                  MEM q1 w \/ MEM (Not q1) w [82]
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_CASES]),9,14,16,18,76,75,74,73,72,78,81;
                  MEM q1 w ==> MEM q1 w \/ MEM q2 w [83]
                  proof
                    assume MEM q1 w [84];
                  qed
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"] (ASM_REWRITE_TAC []),9,14,16,18,76,75,74,73,72,78,81,84;
                  MEM (Not q1) w ==> MEM q1 w \/ MEM q2 w [85]
                  proof
                    assume MEM (Not q1) w [86];
                    MEM q2 w \/ MEM (Not q2) w [87]
                      by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_CASES]),9,14,16,18,76,75,74,73,72,78,81,86;
                    MEM q2 w ==> MEM q1 w \/ MEM q2 w [88]
                    proof
                      assume MEM q2 w [89];
                    qed
                      by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] (ASM_REWRITE_TAC []),9,14,16,18,76,75,74,73,72,78,81,86,89;
                    MEM (Not q2) w ==> MEM q1 w \/ MEM q2 w [90]
                    proof
                      assume MEM (Not q2) w [91];
                      ~(|-- :form->bool) (Not CONJLIST w) [92]
                        by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT; CONSISTENT]),9,14,16,18,76,75,74,73,72,78,81,86,91;
                      ~(|-- :form->bool) (CONJLIST w --> False) [93]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (REWRITE_TAC [GSYM GL_not_def]),9,14,16,18,76,75,74,73,72,78,81,86,91,92;
                      |-- (CONJLIST w --> q1 --> False) [94]
                        by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] (ASM_MESON_TAC [CONJLIST_IMP_MEM; GL_axiom_not; GL_iff_imp1; GL_imp_trans]),9,14,16,18,76,75,74,73,72,78,81,86,91;
                      |-- (q1 --> CONJLIST w --> False) [95]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (MATCH_MP_TAC GL_imp_swap),9,14,16,18,76,75,74,73,72,78,81,86,91,94;
                      |-- (CONJLIST w --> q2 --> False) [96]
                        by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] (ASM_MESON_TAC [CONJLIST_IMP_MEM; GL_axiom_not; GL_iff_imp1; GL_imp_trans]),9,14,16,18,76,75,74,73,72,78,81,86,91;
                      |-- (q2 --> CONJLIST w --> False) [97]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (MATCH_MP_TAC GL_imp_swap),9,14,16,18,76,75,74,73,72,78,81,86,91,96;
                      |-- (q1 --> CONJLIST w --> False) /\
                      |-- (q2 --> CONJLIST w --> False) [98]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 2 (CONJ_TAC),9,14,16,18,76,75,74,73,72,78,81,86,91,95,97;
                      |-- (q1 || q2 --> CONJLIST w --> False) [99]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (REWRITE_TAC [GL_disj_imp]),9,14,16,18,76,75,74,73,72,78,81,86,91,98;
                      |-- (CONJLIST w --> q1 || q2 --> False) [100]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (MATCH_MP_TAC GL_imp_swap),9,14,16,18,76,75,74,73,72,78,81,86,91,99;
                      |-- (CONJLIST w --> q1 || q2 --> False) /\
                      |-- (CONJLIST w --> q1 || q2) [101]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (ASM_SIMP_TAC [CONJLIST_IMP_MEM]),9,14,16,18,76,75,74,73,72,78,81,86,91,100;
                      ?q.
                          |-- (CONJLIST w --> q --> False) /\
                          |-- (CONJLIST w --> q) [102]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (EXISTS_TAC (parse_term "q1 || q2")),9,14,16,18,76,75,74,73,72,78,81,86,91,101;
                      |-- (CONJLIST w --> False) [103]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (MATCH_MP_TAC GL_frege),9,14,16,18,76,75,74,73,72,78,81,86,91,102;
                      ~(|-- :form->bool) (CONJLIST w --> False) ==> F [104]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (REWRITE_TAC []),9,14,16,18,76,75,74,73,72,78,81,86,91,103;
                      F [105]
                        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 2 (SUBGOAL_THEN (parse_term "~ (|-- (CONJLIST w --> False))") MP_TAC),9,14,16,18,76,75,74,73,72,78,81,86,91,93,104;
                    qed
                      by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"; "hq2"] 1 (REFUTE_THEN (K ALL_TAC)),9,14,16,18,76,75,74,73,72,78,81,86,91,105;
                  qed
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"; "hq1"] 3 (CLAIM_TAC "hq2 | hq2" (parse_term "MEM q2 w \\/ MEM (Not q2) w")),9,14,16,18,76,75,74,73,72,78,81,86,87,88,90;
                qed
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"; "wq1q2"] 3 (CLAIM_TAC "hq1 | hq1" (parse_term "MEM q1 w \\/ MEM (Not q1) w")),9,14,16,18,76,75,74,73,72,78,81,82,83,85;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "q1q2"] 2 (CLAIM_TAC "wq1q2" (parse_term "|-- (CONJLIST w --> q1 || q2)")),9,14,16,18,76,75,74,73,72,78,79,80;
              MEM q1 w \/ MEM q2 w ==> MEM (q1 || q2) w [106]
                by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] (ASM_MESON_TAC [GL_or_left_th; GL_or_right_th; GL_imp_trans]),9,14,16,18,76,75,74,73,72;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] 2 (EQ_TAC),9,14,16,18,76,75,74,73,72,77,106;
            !a0 a1.
                (a0 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a0 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w)) /\
                (a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a1 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w))
                ==> a0 || a1 SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (a0 || a1) w =
                             (holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w \/
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) [107] by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (TRY
  (thenl_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (INTRO_TAC
                                            "![q1] [q2]; q1 q2; sub; !w; w")
                                         (REMOVE_THEN "q1" MP_TAC))
                                      (MATCH_MP_TAC
                                         (MESON []
                                            (parse_term
                                               "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                                   CONJ_TAC)
                                [ASM_MESON_TAC
                                   [SUBFORMULA_TRANS;
                                   SUBFORMULA_INVERSION;
                                   SUBFORMULA_REFL];
                                then_ (INTRO_TAC "sub1 +")
                                  (DISCH_THEN
                                     ((o) MP_TAC
                                        (SPEC (parse_term "w:form list"))))])
                             (REMOVE_THEN "q2" MP_TAC))
                          (MATCH_MP_TAC
                             (MESON []
                                (parse_term
                                   "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                       CONJ_TAC)
                    [ASM_MESON_TAC
                       [SUBFORMULA_TRANS;
                       SUBFORMULA_INVERSION;
                       SUBFORMULA_REFL];
                    then_ (INTRO_TAC "sub2 +")
                      (DISCH_THEN
                         ((o) MP_TAC (SPEC (parse_term "w:form list"))))])
                 (HYP REWRITE_TAC "w" [])) (DISCH_THEN ((o) SUBST1_TAC GSYM)))
           (DISCH_THEN ((o) SUBST1_TAC GSYM)))
        (CLAIM_TAC "rmk"
           (parse_term
              "!q. q SUBFORMULA p ==> (MEM q w <=> |-- (CONJLIST w --> q))")))
     [ASM_MESON_TAC [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE];
     ALL_TAC])),9,14,16,18,71;
            !q1 q2 w.
                (!q.
                     q SUBFORMULA p
                     ==> MEM q w = |-- (CONJLIST w --> q))
                ==> q2 SUBFORMULA p
                ==> q1 SUBFORMULA p
                ==> MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> q1 --> q2 SUBFORMULA p
                ==> MEM (q1 --> q2) w = (MEM q1 w ==> MEM q2 w) [108]
            proof
              let q1 q2 be form;
              let w be (form)list;
              assume !q.
                         q SUBFORMULA p
                         ==> MEM q w = |-- (CONJLIST w --> q) [109];
              assume q2 SUBFORMULA p [110];
              assume q1 SUBFORMULA p [111];
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [112];
              assume q1 --> q2 SUBFORMULA p [113];
              |-- (CONJLIST w --> q1 --> q2)
              ==> |-- (CONJLIST w --> q1)
              ==> |-- (CONJLIST w --> q2) [114]
                by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] (ASM_MESON_TAC [GL_frege; CONJLIST_IMP_MEM]),9,14,16,18,113,112,111,110,109;
              (|-- (CONJLIST w --> q1) ==> |-- (CONJLIST w --> q2))
              ==> |-- (CONJLIST w --> q1 --> q2) [115]
              proof
                assume |-- (CONJLIST w --> q1)
                       ==> |-- (CONJLIST w --> q2) [116];
                MEM q1 w \/ MEM (Not q1) w [117]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_CASES]),9,14,16,18,113,112,111,110,109,116;
                MEM q1 w ==> |-- (CONJLIST w --> q1 --> q2) [118]
                proof
                  assume MEM q1 w [119];
                qed
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] (ASM_MESON_TAC [CONJLIST_IMP_MEM; GL_imp_swap; GL_add_assum]),9,14,16,18,113,112,111,110,109,116,119;
                MEM (Not q1) w ==> |-- (CONJLIST w --> q1 --> q2) [120]
                proof
                  assume MEM (Not q1) w [121];
                  |-- (CONJLIST w && q1 --> Not q1) [122]
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] (ASM_MESON_TAC [CONJLIST_IMP_MEM; GL_imp_trans; GL_and_left_th]),9,14,16,18,113,112,111,110,109,116,121;
                  |-- (CONJLIST w && q1 --> q1) /\
                  |-- (CONJLIST w && q1 --> Not q1) [123]
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 1 (REWRITE_TAC [GL_and_right_th]),9,14,16,18,113,112,111,110,109,116,121,122;
                  |-- (CONJLIST w && q1 --> q1 && Not q1) [124]
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 1 (MATCH_MP_TAC GL_and_intro),9,14,16,18,113,112,111,110,109,116,121,123;
                  |-- (q1 && Not q1 --> q2) [125]
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] (MESON_TAC [GL_nc_th; GL_imp_trans; GL_ex_falso_th]),9,14,16,18,113,112,111,110,109,116,121;
                  |-- (CONJLIST w && q1 --> q1 && Not q1) /\
                  |-- (q1 && Not q1 --> q2) [126]
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 2 (CONJ_TAC),9,14,16,18,113,112,111,110,109,116,121,124,125;
                  ?q. |-- (CONJLIST w && q1 --> q) /\ |-- (q --> q2) [127]
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 1 (EXISTS_TAC (parse_term "q1 && Not q1")),9,14,16,18,113,112,111,110,109,116,121,126;
                  |-- (CONJLIST w && q1 --> q2) [128]
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 1 (MATCH_MP_TAC GL_imp_trans),9,14,16,18,113,112,111,110,109,116,121,127;
                qed
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"; "hq1"] 1 (MATCH_MP_TAC GL_shunt),9,14,16,18,113,112,111,110,109,116,121,128;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"; "imp"] 3 (CLAIM_TAC "hq1 | hq1" (parse_term "MEM q1 w \\/ MEM (Not q1) w")),9,14,16,18,113,112,111,110,109,116,117,118,120;
              |-- (CONJLIST w --> q1 --> q2) =
              (|-- (CONJLIST w --> q1) ==> |-- (CONJLIST w --> q2)) [129]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] 2 (EQ_TAC),9,14,16,18,113,112,111,110,109,114,115;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] 1 (ASM_SIMP_TAC []),9,14,16,18,113,112,111,110,109,129;
            !a0 a1.
                (a0 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a0 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w)) /\
                (a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a1 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w))
                ==> a0 --> a1 SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (a0 --> a1) w =
                             (holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w
                              ==> holds
                                  ({w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))},
                                   R)
                                  V
                                  a1
                                  w)) [130] by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (TRY
  (thenl_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (INTRO_TAC
                                            "![q1] [q2]; q1 q2; sub; !w; w")
                                         (REMOVE_THEN "q1" MP_TAC))
                                      (MATCH_MP_TAC
                                         (MESON []
                                            (parse_term
                                               "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                                   CONJ_TAC)
                                [ASM_MESON_TAC
                                   [SUBFORMULA_TRANS;
                                   SUBFORMULA_INVERSION;
                                   SUBFORMULA_REFL];
                                then_ (INTRO_TAC "sub1 +")
                                  (DISCH_THEN
                                     ((o) MP_TAC
                                        (SPEC (parse_term "w:form list"))))])
                             (REMOVE_THEN "q2" MP_TAC))
                          (MATCH_MP_TAC
                             (MESON []
                                (parse_term
                                   "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                       CONJ_TAC)
                    [ASM_MESON_TAC
                       [SUBFORMULA_TRANS;
                       SUBFORMULA_INVERSION;
                       SUBFORMULA_REFL];
                    then_ (INTRO_TAC "sub2 +")
                      (DISCH_THEN
                         ((o) MP_TAC (SPEC (parse_term "w:form list"))))])
                 (HYP REWRITE_TAC "w" [])) (DISCH_THEN ((o) SUBST1_TAC GSYM)))
           (DISCH_THEN ((o) SUBST1_TAC GSYM)))
        (CLAIM_TAC "rmk"
           (parse_term
              "!q. q SUBFORMULA p ==> (MEM q w <=> |-- (CONJLIST w --> q))")))
     [ASM_MESON_TAC [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE];
     ALL_TAC])),9,14,16,18,108;
            !q1 q2 w.
                (!q.
                     q SUBFORMULA p
                     ==> MEM q w = |-- (CONJLIST w --> q))
                ==> q2 SUBFORMULA p
                ==> q1 SUBFORMULA p
                ==> MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> q1 <-> q2 SUBFORMULA p
                ==> MEM (q1 <-> q2) w = MEM q1 w = MEM q2 w [131]
            proof
              let q1 q2 be form;
              let w be (form)list;
              assume !q.
                         q SUBFORMULA p
                         ==> MEM q w = |-- (CONJLIST w --> q) [132];
              assume q2 SUBFORMULA p [133];
              assume q1 SUBFORMULA p [134];
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [135];
              assume q1 <-> q2 SUBFORMULA p [136];
              |-- (CONJLIST w --> (q1 <-> q2))
              ==> |-- (CONJLIST w --> q1) = |-- (CONJLIST w --> q2) [137] by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"] (MESON_TAC
  [GL_frege;
  GL_add_assum;
  GL_modusponens_th;
  GL_axiom_iffimp1;
  GL_axiom_iffimp2]),9,14,16,18,135,134,133,132;
              |-- (CONJLIST w --> q1) = |-- (CONJLIST w --> q2)
              ==> |-- (CONJLIST w --> (q1 <-> q2)) [138]
              proof
                assume |-- (CONJLIST w --> q1) =
                       |-- (CONJLIST w --> q2) [139];
                !q.
                    q SUBFORMULA p
                    ==> MEM (Not q) w = |-- (CONJLIST w --> Not q) [140]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_NEG_EQ_DERIVABLE]),9,14,16,18,135,134,133,132,139;
                (!q.
                     q SUBFORMULA p
                     ==> MEM (Not q) w = |-- (CONJLIST w --> Not q))
                ==> |-- (CONJLIST w --> q1 --> q2) /\
                    |-- (CONJLIST w --> q2 --> q1) [141]
                proof
                  assume !q.
                             q SUBFORMULA p
                             ==> MEM (Not q) w =
                                 |-- (CONJLIST w --> Not q) [142];
                  |-- (CONJLIST w --> q1) \/
                  |-- (CONJLIST w --> Not q1) [143]
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_CASES]),9,14,16,18,135,134,133,132,139,142;
                  |-- (CONJLIST w --> q1)
                  ==> |-- (CONJLIST w --> q1 --> q2) /\
                      |-- (CONJLIST w --> q2 --> q1) [144]
                  proof
                    assume |-- (CONJLIST w --> q1) [145];
                  qed
                    by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"; "hq1"] (ASM_MESON_TAC [GL_imp_swap; GL_add_assum]),9,14,16,18,135,134,133,132,139,142,145;
                  |-- (CONJLIST w --> Not q1)
                  ==> |-- (CONJLIST w --> q1 --> q2) /\
                      |-- (CONJLIST w --> q2 --> q1) [146]
                  proof
                    assume |-- (CONJLIST w --> Not q1) [147];
                    |-- (CONJLIST w --> q2) \/
                    |-- (CONJLIST w --> Not q2) [148]
                      by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"; "hq1"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_CASES]),9,14,16,18,135,134,133,132,139,142,147;
                    |-- (CONJLIST w --> q2)
                    ==> |-- (CONJLIST w --> q1 --> q2) /\
                        |-- (CONJLIST w --> q2 --> q1) [149]
                    proof
                      assume |-- (CONJLIST w --> q2) [150];
                    qed
                      by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"; "hq1"; "hq2"] (ASM_MESON_TAC [GL_imp_swap; GL_add_assum]),9,14,16,18,135,134,133,132,139,142,147,150;
                    |-- (CONJLIST w --> Not q2)
                    ==> |-- (CONJLIST w --> q1 --> q2) /\
                        |-- (CONJLIST w --> q2 --> q1) [151]
                    proof
                      assume |-- (CONJLIST w --> Not q2) [152];
                    qed by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"; "hq1"; "hq2"] (ASM_MESON_TAC
  [GL_nc_th;
  GL_imp_trans;
  GL_and_intro;
  GL_ex_falso_th;
  GL_imp_swap;
  GL_shunt]),9,14,16,18,135,134,133,132,139,142,147,152;
                  qed
                    by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"; "hq1"] 3 (CLAIM_TAC "hq2 | hq2"
  (parse_term "|-- (CONJLIST w --> q2) \\/ |-- (CONJLIST w --> Not q2)")),9,14,16,18,135,134,133,132,139,142,147,148,149,151;
                qed
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"; "rmk'"] 3 (CLAIM_TAC "hq1 | hq1"
  (parse_term "|-- (CONJLIST w --> q1) \\/ |-- (CONJLIST w --> Not q1)")),9,14,16,18,135,134,133,132,139,142,143,144,146;
                |-- (CONJLIST w --> q1 --> q2) /\
                |-- (CONJLIST w --> q2 --> q1) [153]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] 2 (CLAIM_TAC "rmk'"
  (parse_term
     "!q. q SUBFORMULA p\n          ==> (MEM (Not q) w <=> |-- (CONJLIST w --> Not q))")),9,14,16,18,135,134,133,132,139,140,141;
                |-- (CONJLIST w --> (q1 --> q2) && (q2 --> q1)) [154]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] 1 (MATCH_MP_TAC GL_and_intro),9,14,16,18,135,134,133,132,139,153;
                |-- ((q1 --> q2) && (q2 --> q1) --> (q1 <-> q2)) [155]
                  by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] (MESON_TAC [GL_iff_def_th; GL_iff_imp2]),9,14,16,18,135,134,133,132,139;
                |-- (CONJLIST w --> (q1 --> q2) && (q2 --> q1)) /\
                |-- ((q1 --> q2) && (q2 --> q1) --> (q1 <-> q2)) [156]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] 2 (CONJ_TAC),9,14,16,18,135,134,133,132,139,154,155;
                ?q. |-- (CONJLIST w --> q) /\ |-- (q --> (q1 <-> q2)) [157]
                  by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] 1 (EXISTS_TAC (parse_term "(q1 --> q2) && (q2 --> q1)")),9,14,16,18,135,134,133,132,139,156;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"; "iff"] 1 (MATCH_MP_TAC GL_imp_trans),9,14,16,18,135,134,133,132,139,157;
              |-- (CONJLIST w --> (q1 <-> q2)) =
              |-- (CONJLIST w --> q1) =
              |-- (CONJLIST w --> q2) [158]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "w"; "sub1"; "sub2"; "rmk"] 2 (EQ_TAC),9,14,16,18,135,134,133,132,137,138;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "sub"; "w"; "sub1"; "sub2"; "rmk"] 1 (ASM_SIMP_TAC []),9,14,16,18,136,135,134,133,132,158;
            !a0 a1.
                (a0 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a0 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w)) /\
                (a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a1 w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w))
                ==> a0 <-> a1 SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (a0 <-> a1) w =
                             holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a0
                             w =
                             holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a1
                             w) [159] by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (TRY
  (thenl_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (INTRO_TAC
                                            "![q1] [q2]; q1 q2; sub; !w; w")
                                         (REMOVE_THEN "q1" MP_TAC))
                                      (MATCH_MP_TAC
                                         (MESON []
                                            (parse_term
                                               "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                                   CONJ_TAC)
                                [ASM_MESON_TAC
                                   [SUBFORMULA_TRANS;
                                   SUBFORMULA_INVERSION;
                                   SUBFORMULA_REFL];
                                then_ (INTRO_TAC "sub1 +")
                                  (DISCH_THEN
                                     ((o) MP_TAC
                                        (SPEC (parse_term "w:form list"))))])
                             (REMOVE_THEN "q2" MP_TAC))
                          (MATCH_MP_TAC
                             (MESON []
                                (parse_term
                                   "P /\\ (P /\\ Q ==> R) ==> ((P ==> Q) ==> R)"))))
                       CONJ_TAC)
                    [ASM_MESON_TAC
                       [SUBFORMULA_TRANS;
                       SUBFORMULA_INVERSION;
                       SUBFORMULA_REFL];
                    then_ (INTRO_TAC "sub2 +")
                      (DISCH_THEN
                         ((o) MP_TAC (SPEC (parse_term "w:form list"))))])
                 (HYP REWRITE_TAC "w" [])) (DISCH_THEN ((o) SUBST1_TAC GSYM)))
           (DISCH_THEN ((o) SUBST1_TAC GSYM)))
        (CLAIM_TAC "rmk"
           (parse_term
              "!q. q SUBFORMULA p ==> (MEM q w <=> |-- (CONJLIST w --> q))")))
     [ASM_MESON_TAC [MAXIMAL_CONSISTENT_SUBFORMULA_MEM_EQ_DERIVABLE];
     ALL_TAC])),9,14,16,18,131;
            !w a.
                MAXIMAL_CONSISTENT p w /\
                (!q.
                     MEM q w
                     ==> q SUBFORMULA p \/
                         (?p'. q = Not p' /\ p' SUBFORMULA p))
                ==> Box a SUBFORMULA p
                ==> (a SUBFORMULA p
                     ==> (!w.
                              MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))
                              ==> MEM a w =
                                  holds
                                  ({w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))},
                                   R)
                                  V
                                  a
                                  w))
                ==> MEM (Box a) w =
                    (!w'.
                         w' IN
                         {w | MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))} /\
                         R w w'
                         ==> holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a
                             w') [160]
            proof
              let w be (form)list;
              let a be form;
              assume MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p)) [161];
              assume Box a SUBFORMULA p [162];
              assume a SUBFORMULA p
                     ==> (!w.
                              MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))
                              ==> MEM a w =
                                  holds
                                  ({w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))},
                                   R)
                                  V
                                  a
                                  w) [163];
              a SUBFORMULA Box a /\ Box a SUBFORMULA p [164]
                by MIZ3_HOL_CONTEXT ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"] (ASM_REWRITE_TAC [SUBFORMULA_INVERSION; SUBFORMULA_REFL]),9,14,16,18,163,162,161;
              ?q. a SUBFORMULA q /\ q SUBFORMULA p [165]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"] 1 (EXISTS_TAC (parse_term "Box a")),9,14,16,18,163,162,161,164;
              a SUBFORMULA p [166]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"] 1 (MATCH_MP_TAC SUBFORMULA_TRANS),9,14,16,18,163,162,161,165;
              a SUBFORMULA p
              ==> MEM (Box a) w =
                  (!w'.
                       (MAXIMAL_CONSISTENT p w' /\
                        (!q.
                             MEM q w'
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                       R w w'
                       ==> holds
                           ({w | MAXIMAL_CONSISTENT p w /\
                                 (!q.
                                      MEM q w
                                      ==> q SUBFORMULA p \/
                                          (?p'.
                                               q = Not p' /\
                                               p' SUBFORMULA p))},
                            R)
                           V
                           a
                           w') [167]
              proof
                assume a SUBFORMULA p [168];
                ~({w | MAXIMAL_CONSISTENT p w /\
                       (!q.
                            MEM q w
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))} =
                  {}) /\
                (!x y.
                     R x y
                     ==> (MAXIMAL_CONSISTENT p x /\
                          (!q.
                               MEM q x
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                         MAXIMAL_CONSISTENT p y /\
                         (!q.
                              MEM q y
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                FINITE
                {w | MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))} /\
                (!x.
                     MAXIMAL_CONSISTENT p x /\
                     (!q.
                          MEM q x
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> ~R x x) /\
                (!x y z.
                     (MAXIMAL_CONSISTENT p x /\
                      (!q.
                           MEM q x
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                     (MAXIMAL_CONSISTENT p y /\
                      (!q.
                           MEM q y
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                     (MAXIMAL_CONSISTENT p z /\
                      (!q.
                           MEM q z
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                     R x y /\
                     R y z
                     ==> R x z)
                ==> MEM (Box a) w =
                    (!w'.
                         (MAXIMAL_CONSISTENT p w' /\
                          (!q.
                               MEM q w'
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                         R w w'
                         ==> holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a
                             w') [169]
                proof
                  assume ~({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))} =
                           {}) /\
                         (!x y.
                              R x y
                              ==> (MAXIMAL_CONSISTENT p x /\
                                   (!q.
                                        MEM q x
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))) /\
                                  MAXIMAL_CONSISTENT p y /\
                                  (!q.
                                       MEM q y
                                       ==> q SUBFORMULA p \/
                                           (?p'.
                                                q = Not p' /\
                                                p' SUBFORMULA p))) /\
                         FINITE
                         {w | MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))} /\
                         (!x.
                              MAXIMAL_CONSISTENT p x /\
                              (!q.
                                   MEM q x
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))
                              ==> ~R x x) /\
                         (!x y z.
                              (MAXIMAL_CONSISTENT p x /\
                               (!q.
                                    MEM q x
                                    ==> q SUBFORMULA p \/
                                        (?p'.
                                             q = Not p' /\
                                             p' SUBFORMULA p))) /\
                              (MAXIMAL_CONSISTENT p y /\
                               (!q.
                                    MEM q y
                                    ==> q SUBFORMULA p \/
                                        (?p'.
                                             q = Not p' /\
                                             p' SUBFORMULA p))) /\
                              (MAXIMAL_CONSISTENT p z /\
                               (!q.
                                    MEM q z
                                    ==> q SUBFORMULA p \/
                                        (?p'.
                                             q = Not p' /\
                                             p' SUBFORMULA p))) /\
                              R x y /\
                              R y z
                              ==> R x z) [170];
                  !w'.
                      R w w'
                      ==> (!q.
                               MEM q w'
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> MAXIMAL_CONSISTENT p w'
                      ==> MEM (Box a) w
                      ==> holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          a
                          w' [171]
                  proof
                    let w' be (form)list;
                    assume R w w' [172];
                    assume !q.
                               MEM q w'
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p) [173];
                    assume MAXIMAL_CONSISTENT p w' [174];
                    assume MEM (Box a) w [175];
                    (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM a w =
                             holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a
                             w)
                    ==> holds
                        ({w | MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))},
                         R)
                        V
                        a
                        w' [176]
                    proof
                      assume !w.
                                 MAXIMAL_CONSISTENT p w /\
                                 (!q.
                                      MEM q w
                                      ==> q SUBFORMULA p \/
                                          (?p'.
                                               q = Not p' /\
                                               p' SUBFORMULA p))
                                 ==> MEM a w =
                                     holds
                                     ({w | MAXIMAL_CONSISTENT p w /\
                                           (!q.
                                                MEM q w
                                                ==> q SUBFORMULA p \/
                                                    (?p'.
                                                         q = Not p' /\
                                                         p' SUBFORMULA
                                                         p))},
                                      R)
                                     V
                                     a
                                     w [177];
                      MAXIMAL_CONSISTENT p w' /\
                      (!q.
                           MEM q w'
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p)) [178]
                        by MIZ3_HOL_CONTEXT ["np"; "1"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] (ASM_REWRITE_TAC []),9,16,18,162,161,168,170,175,174,173,172;
                      Box a SUBFORMULA p /\
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p)) [179]
                        by MIZ3_HOL_CONTEXT ["np"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] (ASM_REWRITE_TAC []),9,18,162,161,168,170,175,174,173,172;
                      (!x. R w x ==> MEM a x) ==> MEM a w' [180]
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 1 (DISCH_THEN MATCH_MP_TAC),9,18,162,161,168,170,175,174,173,172,172;
                      MEM (Box a) w = (!x. R w x ==> MEM a x)
                      ==> MEM a w' [181]
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 1 (ASM_REWRITE_TAC []),9,18,162,161,168,170,175,174,173,172,180;
                      (Box a SUBFORMULA p /\
                       MAXIMAL_CONSISTENT p w /\
                       (!q.
                            MEM q w
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))
                       ==> MEM (Box a) w = (!x. R w x ==> MEM a x))
                      ==> MEM a w' [182]
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 2 (ANTS_TAC),9,18,162,161,168,170,175,174,173,172,179,181;
                      MEM a w' [183]
                        by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 1 (REMOVE_THEN "1"
  ((o) MP_TAC (SPECL [parse_term "a: form"; parse_term "w: form list"]))),9,16,18,162,161,168,170,175,174,173,172,182;
                      MEM a w' =
                      holds
                      ({w | MAXIMAL_CONSISTENT p w /\
                            (!q.
                                 MEM q w
                                 ==> q SUBFORMULA p \/
                                     (?p'.
                                          q = Not p' /\ p' SUBFORMULA p))},
                       R)
                      V
                      a
                      w'
                      ==> holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          a
                          w' [184]
                        by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 1 (DISCH_THEN ((o) SUBST1_TAC GSYM)),9,16,18,162,161,168,170,175,174,173,172,183;
                      (MAXIMAL_CONSISTENT p w' /\
                       (!q.
                            MEM q w'
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))
                       ==> MEM a w' =
                           holds
                           ({w | MAXIMAL_CONSISTENT p w /\
                                 (!q.
                                      MEM q w
                                      ==> q SUBFORMULA p \/
                                          (?p'.
                                               q = Not p' /\
                                               p' SUBFORMULA p))},
                            R)
                           V
                           a
                           w')
                      ==> holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          a
                          w' [185]
                        by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 2 (ANTS_TAC),9,16,18,162,161,168,170,175,174,173,172,178,184;
                    qed
                      by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"; "a"] 1 (HYP_TAC "a: +" (SPEC (parse_term "w':form list"))),9,16,18,162,161,168,170,175,174,173,172,177,185;
                  qed
                    by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "boxa"; "maxw'"; "subw'"; "r"] 1 (HYP_TAC "a" (C MATCH_MP (ASSUME (parse_term "a SUBFORMULA p")))),9,16,18,163,162,161,168,170,175,174,173,172,176;
                  MEM (Box a) w
                  ==> (!w'.
                           (MAXIMAL_CONSISTENT p w' /\
                            (!q.
                                 MEM q w'
                                 ==> q SUBFORMULA p \/
                                     (?p'.
                                          q = Not p' /\ p' SUBFORMULA p))) /\
                           R w w'
                           ==> holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w') [186]
                    by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "a"; "sub"; "w"; "suba"; "itf"] 1 (INTRO_TAC "boxa; !w'; (maxw' subw') r"),9,16,18,163,162,161,168,170,171;
                  (!w'.
                       (MAXIMAL_CONSISTENT p w' /\
                        (!q.
                             MEM q w'
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                       R w w'
                       ==> holds
                           ({w | MAXIMAL_CONSISTENT p w /\
                                 (!q.
                                      MEM q w
                                      ==> q SUBFORMULA p \/
                                          (?p'.
                                               q = Not p' /\
                                               p' SUBFORMULA p))},
                            R)
                           V
                           a
                           w')
                  ==> MEM (Box a) w [187]
                  proof
                    assume !w'.
                               (MAXIMAL_CONSISTENT p w' /\
                                (!q.
                                     MEM q w'
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))) /\
                               R w w'
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a
                                   w' [188];
                    Box a SUBFORMULA p /\
                    MAXIMAL_CONSISTENT p w /\
                    (!q.
                         MEM q w
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p)) [189]
                      by MIZ3_HOL_CONTEXT ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"] (ASM_REWRITE_TAC []),9,18,163,162,161,168,170,188;
                    !w'. R w w' ==> MEM a w' [190]
                    proof
                      let w' be (form)list;
                      assume R w w' [191];
                      (MAXIMAL_CONSISTENT p w' /\
                       (!q.
                            MEM q w'
                            ==> q SUBFORMULA p \/
                                (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                      R w w' [192]
                        by MIZ3_HOL_CONTEXT ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "w'"] (ASM_MESON_TAC []),9,18,163,162,161,168,170,191;
                      (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w)
                      ==> holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          a
                          w'
                      ==> MEM a w' [193]
                      proof
                        assume !w.
                                   MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))
                                   ==> MEM a w =
                                       holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w [194];
                        MAXIMAL_CONSISTENT p w' /\
                        (!q.
                             MEM q w'
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p)) [195]
                          by MIZ3_HOL_CONTEXT ["np"; "val"; "sub"; "w"; "suba"; "itf"; "w'"] (ASM_MESON_TAC []),9,18,162,161,168,170,191;
                        MEM a w' ==> MEM a w' [196]
                          by MIZ3_HOL_CONTEXT ["np"; "val"; "sub"; "w"; "suba"; "itf"; "w'"] (REWRITE_TAC []),9,18,162,161,168,170,191;
                        MEM a w' =
                        holds
                        ({w | MAXIMAL_CONSISTENT p w /\
                              (!q.
                                   MEM q w
                                   ==> q SUBFORMULA p \/
                                       (?p'.
                                            q = Not p' /\
                                            p' SUBFORMULA p))},
                         R)
                        V
                        a
                        w'
                        ==> holds
                            ({w | MAXIMAL_CONSISTENT p w /\
                                  (!q.
                                       MEM q w
                                       ==> q SUBFORMULA p \/
                                           (?p'.
                                                q = Not p' /\
                                                p' SUBFORMULA p))},
                             R)
                            V
                            a
                            w'
                        ==> MEM a w' [197]
                          by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "w'"] 1 (DISCH_THEN ((o) SUBST1_TAC GSYM)),9,18,162,161,168,170,191,196;
                        (MAXIMAL_CONSISTENT p w' /\
                         (!q.
                              MEM q w'
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM a w' =
                             holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             a
                             w')
                        ==> holds
                            ({w | MAXIMAL_CONSISTENT p w /\
                                  (!q.
                                       MEM q w
                                       ==> q SUBFORMULA p \/
                                           (?p'.
                                                q = Not p' /\
                                                p' SUBFORMULA p))},
                             R)
                            V
                            a
                            w'
                        ==> MEM a w' [198]
                          by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "w'"] 2 (ANTS_TAC),9,18,162,161,168,170,191,195,197;
                      qed
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "sub"; "w"; "suba"; "itf"; "w'"; "a"] 1 (HYP_TAC "a: +" (SPEC (parse_term "w':form list"))),9,18,162,161,168,170,191,194,198;
                      holds
                      ({w | MAXIMAL_CONSISTENT p w /\
                            (!q.
                                 MEM q w
                                 ==> q SUBFORMULA p \/
                                     (?p'.
                                          q = Not p' /\ p' SUBFORMULA p))},
                       R)
                      V
                      a
                      w'
                      ==> MEM a w' [199]
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "w'"] 1 (HYP_TAC "a" (C MATCH_MP (ASSUME (parse_term "a SUBFORMULA p")))),9,18,163,162,161,168,170,191,193;
                      ((MAXIMAL_CONSISTENT p w' /\
                        (!q.
                             MEM q w'
                             ==> q SUBFORMULA p \/
                                 (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                       R w w'
                       ==> holds
                           ({w | MAXIMAL_CONSISTENT p w /\
                                 (!q.
                                      MEM q w
                                      ==> q SUBFORMULA p \/
                                          (?p'.
                                               q = Not p' /\
                                               p' SUBFORMULA p))},
                            R)
                           V
                           a
                           w')
                      ==> MEM a w' [200]
                        by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "w'"] 2 (ANTS_TAC),9,18,163,162,161,168,170,191,192,199;
                    qed
                      by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"; "w'"] 1 (REMOVE_THEN "3" ((o) MP_TAC (SPEC (parse_term "w':form list")))),9,18,163,162,161,168,170,188,191,200;
                    !x. R w x ==> MEM a x [201]
                      by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"] 1 (INTRO_TAC "![w']; w'"),9,18,163,162,161,168,170,188,190;
                    MEM (Box a) w = (!x. R w x ==> MEM a x)
                    ==> MEM (Box a) w [202]
                      by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"] 1 (DISCH_THEN SUBST1_TAC),9,18,163,162,161,168,170,188,201;
                    (Box a SUBFORMULA p /\
                     MAXIMAL_CONSISTENT p w /\
                     (!q.
                          MEM q w
                          ==> q SUBFORMULA p \/
                              (?p'. q = Not p' /\ p' SUBFORMULA p))
                     ==> MEM (Box a) w = (!x. R w x ==> MEM a x))
                    ==> MEM (Box a) w [203]
                      by MIZ3_HOL_BRANCHES ["np"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"] 2 (ANTS_TAC),9,18,163,162,161,168,170,188,189,202;
                  qed
                    by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "a"; "sub"; "w"; "suba"; "itf"; "3"] 1 (REMOVE_THEN "1"
  ((o) MP_TAC (SPECL [parse_term "a:form"; parse_term "w:form list"]))),9,16,18,163,162,161,168,170,188,203;
                qed
                  by MIZ3_HOL_BRANCHES ["np"; "1"; "val"; "a"; "sub"; "w"; "suba"; "itf"] 2 (EQ_TAC),9,16,18,163,162,161,168,170,186,187;
              qed
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"; "suba"] 1 (HYP_TAC "itf" (REWRITE_RULE [ITF; IN_ELIM_THM])),9,14,16,18,163,162,161,168,169;
              MEM (Box a) w =
              (!w'.
                   (MAXIMAL_CONSISTENT p w' /\
                    (!q.
                         MEM q w'
                         ==> q SUBFORMULA p \/
                             (?p'. q = Not p' /\ p' SUBFORMULA p))) /\
                   R w w'
                   ==> holds
                       ({w | MAXIMAL_CONSISTENT p w /\
                             (!q.
                                  MEM q w
                                  ==> q SUBFORMULA p \/
                                      (?p'.
                                           q = Not p' /\
                                           p' SUBFORMULA p))},
                        R)
                       V
                       a
                       w') [204]
                by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"] 2 (CLAIM_TAC "suba" (parse_term "a SUBFORMULA p")),9,14,16,18,163,162,161,166,167;
            qed
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "a"; "sub"; "w"] 1 (REWRITE_TAC [holds; IN_ELIM_THM]),9,14,16,18,163,162,161,204;
            !a.
                (a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM a w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a
                              w))
                ==> Box a SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM (Box a) w =
                             (!w'.
                                  w' IN
                                  {w | MAXIMAL_CONSISTENT p w /\
                                       (!q.
                                            MEM q w
                                            ==> q SUBFORMULA p \/
                                                (?p'.
                                                     q = Not p' /\
                                                     p' SUBFORMULA p))} /\
                                  R w w'
                                  ==> holds
                                      ({w | MAXIMAL_CONSISTENT p w /\
                                            (!q.
                                                 MEM q w
                                                 ==> q SUBFORMULA p \/
                                                     (?p'.
                                                          q = Not p' /\
                                                          p' SUBFORMULA
                                                          p))},
                                       R)
                                      V
                                      a
                                      w')) [205]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (INTRO_TAC "!a; a; sub; !w; w"),9,14,16,18,160;
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w /\
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w \/
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a1
                                   w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              (!w'.
                                   w' IN
                                   {w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))} /\
                                   R w w'
                                   ==> holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w'))) [206]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 5 (REPEAT CONJ_TAC),9,14,16,18,70,107,130,159,205;
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Not a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Not a) w =
                              ~holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w /\
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w \/
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a1
                                   w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              (!w'.
                                   w' IN
                                   {w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))} /\
                                   R w w'
                                   ==> holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w'))) [207]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 2 (CONJ_TAC),9,14,16,18,62,206;
            (!a.
                 Atom a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Atom a) w = V a w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Not a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Not a) w =
                              ~holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w /\
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w \/
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a1
                                   w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              (!w'.
                                   w' IN
                                   {w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))} /\
                                   R w w'
                                   ==> holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w'))) [208]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 2 (CONJ_TAC),9,14,16,18,46,207;
            (True SUBFORMULA p
             ==> (!w.
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> MEM True w)) /\
            (!a.
                 Atom a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Atom a) w = V a w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Not a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Not a) w =
                              ~holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w /\
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w \/
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a1
                                   w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              (!w'.
                                   w' IN
                                   {w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))} /\
                                   R w w'
                                   ==> holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w'))) [209]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 2 (CONJ_TAC),9,14,16,18,45,208;
            (False SUBFORMULA p
             ==> (!w.
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> ~MEM False w)) /\
            (True SUBFORMULA p
             ==> (!w.
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> MEM True w)) /\
            (!a.
                 Atom a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Atom a) w = V a w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Not a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Not a) w =
                              ~holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w /\
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w \/
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              (holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w
                               ==> holds
                                   ({w | MAXIMAL_CONSISTENT p w /\
                                         (!q.
                                              MEM q w
                                              ==> q SUBFORMULA p \/
                                                  (?p'.
                                                       q = Not p' /\
                                                       p' SUBFORMULA p))},
                                    R)
                                   V
                                   a1
                                   w))) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a0
                              w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              a1
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              (!w'.
                                   w' IN
                                   {w | MAXIMAL_CONSISTENT p w /\
                                        (!q.
                                             MEM q w
                                             ==> q SUBFORMULA p \/
                                                 (?p'.
                                                      q = Not p' /\
                                                      p' SUBFORMULA p))} /\
                                   R w w'
                                   ==> holds
                                       ({w | MAXIMAL_CONSISTENT p w /\
                                             (!q.
                                                  MEM q w
                                                  ==> q SUBFORMULA p \/
                                                      (?p'.
                                                           q = Not p' /\
                                                           p' SUBFORMULA
                                                           p))},
                                        R)
                                       V
                                       a
                                       w'))) [210]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 2 (CONJ_TAC),9,14,16,18,25,209;
            (False SUBFORMULA p
             ==> (!w.
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> MEM False w =
                          holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          False
                          w)) /\
            (True SUBFORMULA p
             ==> (!w.
                      MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))
                      ==> MEM True w =
                          holds
                          ({w | MAXIMAL_CONSISTENT p w /\
                                (!q.
                                     MEM q w
                                     ==> q SUBFORMULA p \/
                                         (?p'.
                                              q = Not p' /\
                                              p' SUBFORMULA p))},
                           R)
                          V
                          True
                          w)) /\
            (!a.
                 Atom a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Atom a) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (Atom a)
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Not a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Not a) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (Not a)
                              w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 && a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 && a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (a0 && a1)
                              w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 || a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 || a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (a0 || a1)
                              w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 --> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 --> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (a0 --> a1)
                              w)) /\
            (!a0 a1.
                 (a0 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a0 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a0
                               w)) /\
                 (a1 SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a1 w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a1
                               w))
                 ==> a0 <-> a1 SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (a0 <-> a1) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (a0 <-> a1)
                              w)) /\
            (!a.
                 (a SUBFORMULA p
                  ==> (!w.
                           MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))
                           ==> MEM a w =
                               holds
                               ({w | MAXIMAL_CONSISTENT p w /\
                                     (!q.
                                          MEM q w
                                          ==> q SUBFORMULA p \/
                                              (?p'.
                                                   q = Not p' /\
                                                   p' SUBFORMULA p))},
                                R)
                               V
                               a
                               w))
                 ==> Box a SUBFORMULA p
                 ==> (!w.
                          MAXIMAL_CONSISTENT p w /\
                          (!q.
                               MEM q w
                               ==> q SUBFORMULA p \/
                                   (?p'. q = Not p' /\ p' SUBFORMULA p))
                          ==> MEM (Box a) w =
                              holds
                              ({w | MAXIMAL_CONSISTENT p w /\
                                    (!q.
                                         MEM q w
                                         ==> q SUBFORMULA p \/
                                             (?p'.
                                                  q = Not p' /\
                                                  p' SUBFORMULA p))},
                               R)
                              V
                              (Box a)
                              w)) [211]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (REWRITE_TAC [holds]),9,14,16,18,210;
            !q.
                q SUBFORMULA p
                ==> (!w.
                         MAXIMAL_CONSISTENT p w /\
                         (!q.
                              MEM q w
                              ==> q SUBFORMULA p \/
                                  (?p'. q = Not p' /\ p' SUBFORMULA p))
                         ==> MEM q w =
                             holds
                             ({w | MAXIMAL_CONSISTENT p w /\
                                   (!q.
                                        MEM q w
                                        ==> q SUBFORMULA p \/
                                            (?p'.
                                                 q = Not p' /\
                                                 p' SUBFORMULA p))},
                              R)
                             V
                             q
                             w) [212]
              by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (MATCH_MP_TAC form_INDUCT),9,14,16,18,211;
          qed
            by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (SPEC_TAC ((parse_term "q:form"), (parse_term "q:form"))),9,14,16,18,212;
        qed
          by MIZ3_HOL_BRANCHES ["np"; "itf"; "val"; "1"] 1 (HYP_TAC "val" (REWRITE_RULE [FORALL_IN_GSPEC])),9,14,12,16,17;
        q SUBFORMULA p
        ==> (!w.
                 MAXIMAL_CONSISTENT p w /\
                 (!q.
                      MEM q w
                      ==> q SUBFORMULA p \/
                          (?p'. q = Not p' /\ p' SUBFORMULA p))
                 ==> MEM q w =
                     holds
                     ({w | MAXIMAL_CONSISTENT p w /\
                           (!q.
                                MEM q w
                                ==> q SUBFORMULA p \/
                                    (?p'.
                                         q = Not p' /\ p' SUBFORMULA p))},
                      R)
                     V
                     q
                     w) [213]
          by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"] 1 (HYP_TAC "1" (REWRITE_RULE [IN_ELIM_THM])),9,14,13,12,15;
        !w.
            MAXIMAL_CONSISTENT p w /\
            (!q.
                 MEM q w
                 ==> q SUBFORMULA p \/
                     (?p'. q = Not p' /\ p' SUBFORMULA p))
            ==> MEM q w =
                holds
                ({w | MAXIMAL_CONSISTENT p w /\
                      (!q.
                           MEM q w
                           ==> q SUBFORMULA p \/
                               (?p'. q = Not p' /\ p' SUBFORMULA p))},
                 R)
                V
                q
                w [214]
          by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "q"] 1 (REMOVE_THEN "q" MP_TAC),9,14,13,12,11,213;
      qed
        by MIZ3_HOL_BRANCHES ["np"; "itf"; "1"; "val"; "q"] 1 (REWRITE_TAC [FORALL_IN_GSPEC]),9,14,13,12,11,214;
    qed
      by MIZ3_HOL_BRANCHES ["np"; "W"; "itf"; "1"; "val"; "q"] 1 (REMOVE_THEN "W" SUBST_VAR_TAC),9,8,7,6,5,4,10;
    ~(|-- p :bool) /\
    ((W =
    {w | MAXIMAL_CONSISTENT p w /\
    (!q.
      MEM q w
      ==> q SUBFORMULA p \/ (?p'. q = Not p' /\ p' SUBFORMULA p))} /\
    ITF (W,R) /\
    (!q w.
    Box q SUBFORMULA p /\ w IN W
    ==> MEM (Box q) w = (!x. R w x ==> MEM q x))) /\
    (!a w. w IN W ==> V a w = (MEM (Atom a) w /\ Atom a SUBFORMULA p))) /\
    q SUBFORMULA p
    ==> (!w. w IN W ==> MEM q w = holds (W,R) V q w) [215]
      by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "np ((W itf 1) val) q"),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_STANDARD_MODEL; GL_STANDARD_FRAME; SUBSENTENCE_CASES]),215;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extension Lemma.                                                          *)
(* Every consistent list of formulae can be extended to a maximal consistent *)
(* list by a construction similar to Lindenbaum's extension.                 *)
(* ------------------------------------------------------------------------- *)

let EXTEND_MAXIMAL_CONSISTENT = Miz3_inline.prove
 (`!p X. CONSISTENT X /\
         (!q. MEM q X ==> q SUBSENTENCE p)
         ==> ?M. MAXIMAL_CONSISTENT p M /\
                 (!q. MEM q M ==> q SUBSENTENCE p) /\
                 X SUBLIST M`,
  ("@binding:GL/completeness.ml:485:4:EXTEND_MAXIMAL_CONSISTENT:0", {miz|!(p:form) (X:(form)list).
    (CONSISTENT:(form)list->bool) (X:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (X:(form)list)
         ==> (q:form) SUBSENTENCE (p:form))
    ==> (?(M:(form)list).
             (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (M:(form)list) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                  ==> (q:form) SUBSENTENCE (p:form)) /\
             (X:(form)list) SUBLIST (M:(form)list)) [1]
proof
  let p be form;
  !(X:(form)list).
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (NOREPETITION:(form)list->bool) (X:(form)list)
      ==> (CONSISTENT:(form)list->bool) (X:(form)list)
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [2]
  proof
    let X be (form)list;
    assume !(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list) [3];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [4];
    assume (NOREPETITION:(form)list->bool) (X:(form)list) [5];
    assume (CONSISTENT:(form)list->bool) (X:(form)list) [6];
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (X:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (X:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) /\
    (X:(form)list) SUBLIST (X:(form)list) [7]
      by MIZ3_HOL_CONTEXT ["X"; "uniq"; "max"; "subf"] (ASM_REWRITE_TAC [SUBLIST_REFL; MAXIMAL_CONSISTENT]),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES ["X"; "uniq"; "max"; "subf"] 1 (EXISTS_TAC (parse_term "X:form list")),6,5,4,3,7;
  !(X:(form)list).
      (CONSISTENT:(form)list->bool) (X:(form)list) /\
      (NOREPETITION:(form)list->bool) (X:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (X:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!X; X uniq max subf"),2;
  !(X:(form)list).
      (CONSISTENT:(form)list->bool) (X:(form)list) /\
      (NOREPETITION:(form)list->bool) (X:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (X:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) []
           ==> (q:form) SUBFORMULA (p:form)) /\
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) [] \/
               (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM]),8;
  !(h:form) (t:(form)list).
      (!(X:(form)list).
           (CONSISTENT:(form)list->bool) (X:(form)list) /\
           (NOREPETITION:(form)list->bool) (X:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                ==> (q:form) SUBFORMULA (p:form)) /\
           (!(q:form).
                (q:form) SUBFORMULA (p:form)
                ==> (MEM:form->(form)list->bool) (q:form)
                    (t:(form)list) \/
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list) \/
                    (MEM:form->(form)list->bool) (Not (q:form))
                    (X:(form)list))
           ==> (?(M:(form)list).
                    (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (X:(form)list) SUBLIST (M:(form)list)))
      ==> (!(X:(form)list).
               (CONSISTENT:(form)list->bool) (X:(form)list) /\
               (NOREPETITION:(form)list->bool) (X:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    ((CONS:form->(form)list->(form)list) (h:form)
                    (t:(form)list))
                    ==> (q:form) SUBFORMULA (p:form)) /\
               (!(q:form).
                    (q:form) SUBFORMULA (p:form)
                    ==> (MEM:form->(form)list->bool) (q:form)
                        ((CONS:form->(form)list->(form)list) (h:form)
                        (t:(form)list)) \/
                        (MEM:form->(form)list->bool) (q:form)
                        (X:(form)list) \/
                        (MEM:form->(form)list->bool) (Not (q:form))
                        (X:(form)list))
               ==> (?(M:(form)list).
                        (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form)) /\
                        (X:(form)list) SUBLIST (M:(form)list))) [10]
  proof
    let h be form;
    let t be (form)list;
    assume !(X:(form)list).
               (CONSISTENT:(form)list->bool) (X:(form)list) /\
               (NOREPETITION:(form)list->bool) (X:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (t:(form)list)
                    ==> (q:form) SUBFORMULA (p:form)) /\
               (!(q:form).
                    (q:form) SUBFORMULA (p:form)
                    ==> (MEM:form->(form)list->bool) (q:form)
                        (t:(form)list) \/
                        (MEM:form->(form)list->bool) (q:form)
                        (X:(form)list) \/
                        (MEM:form->(form)list->bool) (Not (q:form))
                        (X:(form)list))
               ==> (?(M:(form)list).
                        (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form)) /\
                        (X:(form)list) SUBLIST (M:(form)list)) [11];
    !(X:(form)list).
        (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> ((q:form) = (h:form) \/
                  (MEM:form->(form)list->bool) (q:form) (t:(form)list)) \/
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (X:(form)list))
        ==> (!(q:form).
                 (q:form) = (h:form) \/
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form))
        ==> (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form))
        ==> (NOREPETITION:(form)list->bool) (X:(form)list)
        ==> (CONSISTENT:(form)list->bool) (X:(form)list)
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [12]
    proof
      let X be (form)list;
      assume !(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> ((q:form) = (h:form) \/
                      (MEM:form->(form)list->bool) (q:form)
                      (t:(form)list)) \/
                     (MEM:form->(form)list->bool) (q:form)
                     (X:(form)list) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     (X:(form)list) [13];
      assume !(q:form).
                 (q:form) = (h:form) \/
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form) [14];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [15];
      assume (NOREPETITION:(form)list->bool) (X:(form)list) [16];
      assume (CONSISTENT:(form)list->bool) (X:(form)list) [17];
      (MEM:form->(form)list->bool) (h:form) (X:(form)list)
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [18]
      proof
        assume (MEM:form->(form)list->bool) (h:form) (X:(form)list) [19];
        ((CONSISTENT:(form)list->bool) (X:(form)list) /\
         (NOREPETITION:(form)list->bool) (X:(form)list) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form) (X:(form)list)
              ==> (q:form) SUBSENTENCE (p:form)) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form) (t:(form)list)
              ==> (q:form) SUBFORMULA (p:form)) /\
         (!(q:form).
              (q:form) SUBFORMULA (p:form)
              ==> (MEM:form->(form)list->bool) (q:form) (t:(form)list) \/
                  (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                  (MEM:form->(form)list->bool) (Not (q:form))
                  (X:(form)list))
         ==> (?(M:(form)list).
                  (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                  (M:(form)list) /\
                  (!(q:form).
                       (MEM:form->(form)list->bool) (q:form)
                       (M:(form)list)
                       ==> (q:form) SUBSENTENCE (p:form)) /\
                  (X:(form)list) SUBLIST (M:(form)list)))
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [20]
          by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"] (ASM_MESON_TAC []),17,16,15,14,13,19;
      qed
        by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"] 1 (REMOVE_THEN "hpind" ((o) MP_TAC (SPEC (parse_term "X:form list")))),11,17,16,15,14,13,19,20;
      ~(MEM:form->(form)list->bool) (h:form) (X:(form)list)
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [21]
      proof
        assume ~(MEM:form->(form)list->bool) (h:form) (X:(form)list) [22];
        (MEM:form->(form)list->bool) (Not (h:form)) (X:(form)list)
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [23]
        proof
          assume (MEM:form->(form)list->bool) (Not (h:form))
                 (X:(form)list) [24];
          ((CONSISTENT:(form)list->bool) (X:(form)list) /\
           (NOREPETITION:(form)list->bool) (X:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                ==> (q:form) SUBFORMULA (p:form)) /\
           (!(q:form).
                (q:form) SUBFORMULA (p:form)
                ==> (MEM:form->(form)list->bool) (q:form)
                    (t:(form)list) \/
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list) \/
                    (MEM:form->(form)list->bool) (Not (q:form))
                    (X:(form)list))
           ==> (?(M:(form)list).
                    (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (X:(form)list) SUBLIST (M:(form)list)))
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X:(form)list) SUBLIST (M:(form)list)) [25]
            by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"] (ASM_MESON_TAC []),17,16,15,14,13,22,24;
        qed
          by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"] 1 (REMOVE_THEN "hpind" ((o) MP_TAC (SPEC (parse_term "X:form list")))),11,17,16,15,14,13,22,24,25;
        ~(MEM:form->(form)list->bool) (Not (h:form)) (X:(form)list)
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [26]
        proof
          assume ~(MEM:form->(form)list->bool) (Not (h:form))
                  (X:(form)list) [27];
          (CONSISTENT:(form)list->bool)
          ((CONS:form->(form)list->(form)list) (h:form) (X:(form)list))
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X:(form)list) SUBLIST (M:(form)list)) [28]
          proof
            assume (CONSISTENT:(form)list->bool)
                   ((CONS:form->(form)list->(form)list) (h:form)
                   (X:(form)list)) [29];
            !(q:form).
                (q:form) = (h:form) \/
                (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                ==> (q:form) SUBSENTENCE (p:form) [30]
              by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] (ASM_MESON_TAC [SUBLIST; SUBFORMULA_IMP_SUBSENTENCE]),17,16,15,14,13,22,27,29;
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     ((q:form) = (h:form) \/
                      (MEM:form->(form)list->bool) (q:form)
                      (X:(form)list)) \/
                     Not (q:form) = (h:form) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     (X:(form)list)) [31]
              by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] (ASM_MESON_TAC []),17,16,15,14,13,22,27,29;
            (!(q:form).
                 (q:form) = (h:form) \/
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     ((q:form) = (h:form) \/
                      (MEM:form->(form)list->bool) (q:form)
                      (X:(form)list)) \/
                     Not (q:form) = (h:form) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     (X:(form)list)) [32]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 2 (CONJ_TAC),17,16,15,14,13,22,27,29,30,31;
            (CONSISTENT:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (h:form)
            (X:(form)list)) /\
            (NOREPETITION:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (h:form)
            (X:(form)list)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (X:(form)list))
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     (MEM:form->(form)list->bool) (q:form)
                     ((CONS:form->(form)list->(form)list) (h:form)
                     (X:(form)list)) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     ((CONS:form->(form)list->(form)list) (h:form)
                     (X:(form)list))) [33]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (ASM_REWRITE_TAC [NOREPETITION_CLAUSES; MEM]),17,16,15,14,13,22,27,29,32;
            !(M:(form)list).
                (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (M:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form)) /\
                (CONS:form->(form)list->(form)list) (h:form)
                (X:(form)list) SUBLIST
                (M:(form)list)
                ==> (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list)
                ==> (?(M:(form)list).
                         (MAXIMAL_CONSISTENT:form->(form)list->bool)
                         (p:form)
                         (M:(form)list) /\
                         (!(q:form).
                              (MEM:form->(form)list->bool) (q:form)
                              (M:(form)list)
                              ==> (q:form) SUBSENTENCE (p:form)) /\
                         (X:(form)list) SUBLIST (M:(form)list)) [34]
            proof
              let M be (form)list;
              assume (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (CONS:form->(form)list->(form)list) (h:form)
                     (X:(form)list) SUBLIST
                     (M:(form)list) [35];
              assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                     (M:(form)list) [36];
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (!(x:form).
                   (x:form) = (h:form) \/
                   (MEM:form->(form)list->bool) (x:form) (X:(form)list)
                   ==> (MEM:form->(form)list->bool) (x:form)
                       (M:(form)list))
              ==> (!(x:form).
                       (MEM:form->(form)list->bool) (x:form)
                       (X:(form)list)
                       ==> (MEM:form->(form)list->bool) (x:form)
                           (M:(form)list)) [37]
                by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"] (MESON_TAC []),17,16,15,14,13,22,27,29,36;
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (CONS:form->(form)list->(form)list) (h:form)
              (X:(form)list) SUBLIST
              (M:(form)list)
              ==> (X:(form)list) SUBLIST (M:(form)list) [38]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"] 1 (REWRITE_TAC [SUBLIST; MEM]),17,16,15,14,13,22,27,29,36,37;
              (X:(form)list) SUBLIST (M:(form)list) [39]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (REMOVE_THEN "sub" MP_TAC),17,16,15,14,13,22,27,29,36,35,38;
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (M:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (X:(form)list) SUBLIST (M:(form)list) [40]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,22,27,29,36,35,39;
            qed
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (EXISTS_TAC (parse_term "M:form list")),17,16,15,14,13,22,27,29,36,35,40;
            (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (CONS:form->(form)list->(form)list) (h:form)
                 (X:(form)list) SUBLIST
                 (M:(form)list))
            ==> (?(M:(form)list).
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (M:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (X:(form)list) SUBLIST (M:(form)list)) [41]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (INTRO_TAC "@M. max sub"),17,16,15,14,13,22,27,29,34;
            ((CONSISTENT:(form)list->bool)
             ((CONS:form->(form)list->(form)list) (h:form)
             (X:(form)list)) /\
             (NOREPETITION:(form)list->bool)
             ((CONS:form->(form)list->(form)list) (h:form)
             (X:(form)list)) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form)
                  ((CONS:form->(form)list->(form)list) (h:form)
                  (X:(form)list))
                  ==> (q:form) SUBSENTENCE (p:form)) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                  ==> (q:form) SUBFORMULA (p:form)) /\
             (!(q:form).
                  (q:form) SUBFORMULA (p:form)
                  ==> (MEM:form->(form)list->bool) (q:form)
                      (t:(form)list) \/
                      (MEM:form->(form)list->bool) (q:form)
                      ((CONS:form->(form)list->(form)list) (h:form)
                      (X:(form)list)) \/
                      (MEM:form->(form)list->bool) (Not (q:form))
                      ((CONS:form->(form)list->(form)list) (h:form)
                      (X:(form)list)))
             ==> (?(M:(form)list).
                      (MAXIMAL_CONSISTENT:form->(form)list->bool)
                      (p:form)
                      (M:(form)list) /\
                      (!(q:form).
                           (MEM:form->(form)list->bool) (q:form)
                           (M:(form)list)
                           ==> (q:form) SUBSENTENCE (p:form)) /\
                      (CONS:form->(form)list->(form)list) (h:form)
                      (X:(form)list) SUBLIST
                      (M:(form)list)))
            ==> (?(M:(form)list).
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (M:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (X:(form)list) SUBLIST (M:(form)list)) [42]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 2 (ANTS_TAC),17,16,15,14,13,22,27,29,33,41;
          qed
            by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (REMOVE_THEN "hpind" ((o) MP_TAC (SPEC (parse_term "CONS (h:form) X")))),11,17,16,15,14,13,22,27,29,42;
          ~(CONSISTENT:(form)list->bool)
           ((CONS:form->(form)list->(form)list) (h:form)
           (X:(form)list))
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X:(form)list) SUBLIST (M:(form)list)) [43]
          proof
            assume ~(CONSISTENT:(form)list->bool)
                    ((CONS:form->(form)list->(form)list) (h:form)
                    (X:(form)list)) [44];
            (CONSISTENT:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (Not (h:form))
            (X:(form)list)) [45]
              by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] (ASM_MESON_TAC [CONSISTENT_EM]),17,16,15,14,13,22,27,44;
            (!(q:form).
                 (q:form) = Not (h:form) \/
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     ((q:form) = Not (h:form) \/
                      (MEM:form->(form)list->bool) (q:form)
                      (X:(form)list)) \/
                     Not (q:form) = Not (h:form) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     (X:(form)list)) [46]
              by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] (ASM_MESON_TAC [SUBLIST; SUBSENTENCE_RULES]),17,16,15,14,13,22,27,44;
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form)
                 ((CONS:form->(form)list->(form)list) (Not (h:form))
                 (X:(form)list))
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     (MEM:form->(form)list->bool) (q:form)
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list)) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list))) [47]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (REWRITE_TAC [MEM]),17,16,15,14,13,22,27,44,46;
            (CONSISTENT:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (Not (h:form))
            (X:(form)list)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form)
                 ((CONS:form->(form)list->(form)list) (Not (h:form))
                 (X:(form)list))
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     (MEM:form->(form)list->bool) (q:form)
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list)) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list))) [48]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 2 (CONJ_TAC),17,16,15,14,13,22,27,44,45,47;
            (CONSISTENT:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (Not (h:form))
            (X:(form)list)) /\
            (NOREPETITION:(form)list->bool)
            ((CONS:form->(form)list->(form)list) (Not (h:form))
            (X:(form)list)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form)
                 ((CONS:form->(form)list->(form)list) (Not (h:form))
                 (X:(form)list))
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                 ==> (q:form) SUBFORMULA (p:form)) /\
            (!(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (t:(form)list) \/
                     (MEM:form->(form)list->bool) (q:form)
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list)) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     ((CONS:form->(form)list->(form)list)
                      (Not (h:form))
                     (X:(form)list))) [49]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (ASM_REWRITE_TAC [NOREPETITION_CLAUSES]),17,16,15,14,13,22,27,44,48;
            !(M:(form)list).
                (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (M:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form)) /\
                (CONS:form->(form)list->(form)list) (Not (h:form))
                (X:(form)list) SUBLIST
                (M:(form)list)
                ==> (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list)
                ==> (?(M:(form)list).
                         (MAXIMAL_CONSISTENT:form->(form)list->bool)
                         (p:form)
                         (M:(form)list) /\
                         (!(q:form).
                              (MEM:form->(form)list->bool) (q:form)
                              (M:(form)list)
                              ==> (q:form) SUBSENTENCE (p:form)) /\
                         (X:(form)list) SUBLIST (M:(form)list)) [50]
            proof
              let M be (form)list;
              assume (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (CONS:form->(form)list->(form)list) (Not (h:form))
                     (X:(form)list) SUBLIST
                     (M:(form)list) [51];
              assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                     (M:(form)list) [52];
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (!(x:form).
                   (x:form) = Not (h:form) \/
                   (MEM:form->(form)list->bool) (x:form) (X:(form)list)
                   ==> (MEM:form->(form)list->bool) (x:form)
                       (M:(form)list))
              ==> (!(x:form).
                       (MEM:form->(form)list->bool) (x:form)
                       (X:(form)list)
                       ==> (MEM:form->(form)list->bool) (x:form)
                           (M:(form)list)) [53]
                by MIZ3_HOL_CONTEXT ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"] (MESON_TAC []),17,16,15,14,13,22,27,44,52;
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (CONS:form->(form)list->(form)list) (Not (h:form))
              (X:(form)list) SUBLIST
              (M:(form)list)
              ==> (X:(form)list) SUBLIST (M:(form)list) [54]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"] 1 (REWRITE_TAC [SUBLIST; MEM]),17,16,15,14,13,22,27,44,52,53;
              (X:(form)list) SUBLIST (M:(form)list) [55]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (REMOVE_THEN "sub" MP_TAC),17,16,15,14,13,22,27,44,52,51,54;
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (M:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (X:(form)list) SUBLIST (M:(form)list) [56]
                by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,22,27,44,52,51,55;
            qed
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"; "max"; "sub"] 1 (EXISTS_TAC (parse_term "M:form list")),17,16,15,14,13,22,27,44,52,51,56;
            (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (CONS:form->(form)list->(form)list) (Not (h:form))
                 (X:(form)list) SUBLIST
                 (M:(form)list))
            ==> (?(M:(form)list).
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (M:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (X:(form)list) SUBLIST (M:(form)list)) [57]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (INTRO_TAC "@M. max sub"),17,16,15,14,13,22,27,44,50;
            ((CONSISTENT:(form)list->bool)
             ((CONS:form->(form)list->(form)list) (Not (h:form))
             (X:(form)list)) /\
             (NOREPETITION:(form)list->bool)
             ((CONS:form->(form)list->(form)list) (Not (h:form))
             (X:(form)list)) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form)
                  ((CONS:form->(form)list->(form)list) (Not (h:form))
                  (X:(form)list))
                  ==> (q:form) SUBSENTENCE (p:form)) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form) (t:(form)list)
                  ==> (q:form) SUBFORMULA (p:form)) /\
             (!(q:form).
                  (q:form) SUBFORMULA (p:form)
                  ==> (MEM:form->(form)list->bool) (q:form)
                      (t:(form)list) \/
                      (MEM:form->(form)list->bool) (q:form)
                      ((CONS:form->(form)list->(form)list)
                       (Not (h:form))
                      (X:(form)list)) \/
                      (MEM:form->(form)list->bool) (Not (q:form))
                      ((CONS:form->(form)list->(form)list)
                       (Not (h:form))
                      (X:(form)list)))
             ==> (?(M:(form)list).
                      (MAXIMAL_CONSISTENT:form->(form)list->bool)
                      (p:form)
                      (M:(form)list) /\
                      (!(q:form).
                           (MEM:form->(form)list->bool) (q:form)
                           (M:(form)list)
                           ==> (q:form) SUBSENTENCE (p:form)) /\
                      (CONS:form->(form)list->(form)list)
                      (Not (h:form))
                      (X:(form)list) SUBLIST
                      (M:(form)list)))
            ==> (?(M:(form)list).
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (M:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (X:(form)list) SUBLIST (M:(form)list)) [58]
              by MIZ3_HOL_BRANCHES ["cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 2 (ANTS_TAC),17,16,15,14,13,22,27,44,49,57;
            ?(M:(form)list).
                (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                (M:(form)list) /\
                (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (M:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form)) /\
                (X:(form)list) SUBLIST (M:(form)list) [59]
              by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (REMOVE_THEN "hpind" ((o) MP_TAC (SPEC (parse_term "CONS (Not h) X")))),11,17,16,15,14,13,22,27,44,58;
          qed
            by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"; "consh"] 1 (ALL_TAC),11,17,16,15,14,13,22,27,44,59;
          ?(M:(form)list).
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (M:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (X:(form)list) SUBLIST (M:(form)list) [60]
            by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"] 2 (LABEL_ASM_CASES_TAC "consh" (parse_term "CONSISTENT (CONS (h:form) X)")),11,17,16,15,14,13,22,27,28,43;
        qed
          by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"; "nhmemX"] 1 (ALL_TAC),11,17,16,15,14,13,22,27,60;
        ?(M:(form)list).
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (X:(form)list) SUBLIST (M:(form)list) [61]
          by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"] 2 (LABEL_ASM_CASES_TAC "nhmemX" (parse_term "MEM (Not h) X")),11,17,16,15,14,13,22,23,26;
      qed
        by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"; "hmemX"] 1 (ALL_TAC),11,17,16,15,14,13,22,61;
    qed
      by MIZ3_HOL_BRANCHES ["hpind"; "cons"; "uniq"; "qmem"; "qmem'"; "subf"] 2 (LABEL_ASM_CASES_TAC "hmemX" (parse_term "MEM (h:form) X")),11,17,16,15,14,13,18,21;
    !(X:(form)list).
        (CONSISTENT:(form)list->bool) (X:(form)list) /\
        (NOREPETITION:(form)list->bool) (X:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (X:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (!(q:form).
             (q:form) = (h:form) \/
             (MEM:form->(form)list->bool) (q:form) (t:(form)list)
             ==> (q:form) SUBFORMULA (p:form)) /\
        (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> ((q:form) = (h:form) \/
                  (MEM:form->(form)list->bool) (q:form) (t:(form)list)) \/
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (X:(form)list))
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [62]
      by MIZ3_HOL_BRANCHES ["hpind"] 1 (INTRO_TAC "!X; cons uniq qmem qmem' subf"),11,12;
    !(X:(form)list).
        (CONSISTENT:(form)list->bool) (X:(form)list) /\
        (NOREPETITION:(form)list->bool) (X:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (X:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list))
             ==> (q:form) SUBFORMULA (p:form)) /\
        (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> (MEM:form->(form)list->bool) (q:form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (t:(form)list)) \/
                 (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (X:(form)list))
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X:(form)list) SUBLIST (M:(form)list)) [63]
      by MIZ3_HOL_BRANCHES ["hpind"] 1 (REWRITE_TAC [MEM]),11,62;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),11,63;
  !(L:(form)list) (X:(form)list).
      (CONSISTENT:(form)list->bool) (X:(form)list) /\
      (NOREPETITION:(form)list->bool) (X:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (X:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (L:(form)list)
           ==> (q:form) SUBFORMULA (p:form)) /\
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (L:(form)list) \/
               (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list)) [64]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),9,10;
  (!(L:(form)list) (X:(form)list).
       (CONSISTENT:(form)list->bool) (X:(form)list) /\
       (NOREPETITION:(form)list->bool) (X:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (X:(form)list)
            ==> (q:form) SUBSENTENCE (p:form)) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (L:(form)list)
            ==> (q:form) SUBFORMULA (p:form)) /\
       (!(q:form).
            (q:form) SUBFORMULA (p:form)
            ==> (MEM:form->(form)list->bool) (q:form) (L:(form)list) \/
                (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                (MEM:form->(form)list->bool) (Not (q:form))
                (X:(form)list))
       ==> (?(M:(form)list).
                (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                (M:(form)list) /\
                (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (M:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form)) /\
                (X:(form)list) SUBLIST (M:(form)list)))
  ==> (!(X:(form)list).
           (CONSISTENT:(form)list->bool) (X:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))
           ==> (?(M:(form)list).
                    (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (X:(form)list) SUBLIST (M:(form)list))) [65]
  proof
    assume !(L:(form)list) (X:(form)list).
               (CONSISTENT:(form)list->bool) (X:(form)list) /\
               (NOREPETITION:(form)list->bool) (X:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (L:(form)list)
                    ==> (q:form) SUBFORMULA (p:form)) /\
               (!(q:form).
                    (q:form) SUBFORMULA (p:form)
                    ==> (MEM:form->(form)list->bool) (q:form)
                        (L:(form)list) \/
                        (MEM:form->(form)list->bool) (q:form)
                        (X:(form)list) \/
                        (MEM:form->(form)list->bool) (Not (q:form))
                        (X:(form)list))
               ==> (?(M:(form)list).
                        (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form)) /\
                        (X:(form)list) SUBLIST (M:(form)list)) [66];
    !(X':(form)list).
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (X':(form)list)
             ==> (q:form) SUBSENTENCE (p:form))
        ==> (CONSISTENT:(form)list->bool) (X':(form)list)
        ==> (?(M:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (M:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (M:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (X':(form)list) SUBLIST (M:(form)list)) [67]
    proof
      let X' be (form)list;
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (X':(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [68];
      assume (CONSISTENT:(form)list->bool) (X':(form)list) [69];
      !(X:(form)list).
          (X:(form)list) SUBLIST (X':(form)list)
          ==> (X':(form)list) SUBLIST (X:(form)list)
          ==> (NOREPETITION:(form)list->bool) (X:(form)list)
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X':(form)list) SUBLIST (M:(form)list)) [70]
      proof
        let X be (form)list;
        assume (X:(form)list) SUBLIST (X':(form)list) [71];
        assume (X':(form)list) SUBLIST (X:(form)list) [72];
        assume (NOREPETITION:(form)list->bool) (X:(form)list) [73];
        !(L':(form)list).
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (L':(form)list) =
                 ((q:form) SUBFORMULA (p:form)))
            ==> (NOREPETITION:(form)list->bool) (L':(form)list)
            ==> (?(M:(form)list).
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (M:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (M:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (X':(form)list) SUBLIST (M:(form)list)) [74]
        proof
          let L' be (form)list;
          assume !(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (L':(form)list) =
                     ((q:form) SUBFORMULA (p:form)) [75];
          assume (NOREPETITION:(form)list->bool) (L':(form)list) [76];
          (CONSISTENT:(form)list->bool) (X:(form)list) [77]
            by MIZ3_HOL_CONTEXT ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] (ASM_MESON_TAC [CONSISTENT_SUBLIST]),69,68,73,72,71,76,75;
          !(q:form).
              (MEM:form->(form)list->bool) (q:form) (X:(form)list)
              ==> (q:form) SUBSENTENCE (p:form) [78]
            by MIZ3_HOL_CONTEXT ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] (ASM_MESON_TAC [SUBLIST]),69,68,73,72,71,76,75;
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (L':(form)list)
               ==> (q:form) SUBFORMULA (p:form)) /\
          (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form)
                   (L':(form)list) \/
                   (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list)) [79]
            by MIZ3_HOL_CONTEXT ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] (ASM_MESON_TAC [SUBLIST]),69,68,73,72,71,76,75;
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (L':(form)list)
               ==> (q:form) SUBFORMULA (p:form)) /\
          (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form)
                   (L':(form)list) \/
                   (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list)) [80]
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 2 (CONJ_TAC),69,68,73,72,71,76,75,78,79;
          (NOREPETITION:(form)list->bool) (X:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (L':(form)list)
               ==> (q:form) SUBFORMULA (p:form)) /\
          (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form)
                   (L':(form)list) \/
                   (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list)) [81]
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 2 (CONJ_TAC),69,68,73,72,71,76,75,73,80;
          (CONSISTENT:(form)list->bool) (X:(form)list) /\
          (NOREPETITION:(form)list->bool) (X:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (L':(form)list)
               ==> (q:form) SUBFORMULA (p:form)) /\
          (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form)
                   (L':(form)list) \/
                   (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list)) [82]
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 2 (CONJ_TAC),69,68,73,72,71,76,75,77,81;
          !(M:(form)list).
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (X:(form)list) SUBLIST (M:(form)list)
              ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                  (M:(form)list)
              ==> (?(M:(form)list).
                       (MAXIMAL_CONSISTENT:form->(form)list->bool)
                       (p:form)
                       (M:(form)list) /\
                       (!(q:form).
                            (MEM:form->(form)list->bool) (q:form)
                            (M:(form)list)
                            ==> (q:form) SUBSENTENCE (p:form)) /\
                       (X':(form)list) SUBLIST (M:(form)list)) [83]
          proof
            let M be (form)list;
            assume (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X:(form)list) SUBLIST (M:(form)list) [84];
            assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) [85];
            (X':(form)list) SUBLIST (M:(form)list) [86]
              by MIZ3_HOL_CONTEXT ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"; "max"; "sub"] (ASM_MESON_TAC [SUBLIST_TRANS]),69,68,73,72,71,76,75,85,84;
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (X':(form)list) SUBLIST (M:(form)list) [87]
              by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"; "max"; "sub"] 1 (ASM_REWRITE_TAC []),69,68,73,72,71,76,75,85,84,86;
          qed
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"; "max"; "sub"] 1 (EXISTS_TAC (parse_term "M:form list")),69,68,73,72,71,76,75,85,84,87;
          (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form)) /\
               (X:(form)list) SUBLIST (M:(form)list))
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X':(form)list) SUBLIST (M:(form)list)) [88]
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 1 (INTRO_TAC "@M. max sub"),69,68,73,72,71,76,75,83;
          ((CONSISTENT:(form)list->bool) (X:(form)list) /\
           (NOREPETITION:(form)list->bool) (X:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (X:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (L':(form)list)
                ==> (q:form) SUBFORMULA (p:form)) /\
           (!(q:form).
                (q:form) SUBFORMULA (p:form)
                ==> (MEM:form->(form)list->bool) (q:form)
                    (L':(form)list) \/
                    (MEM:form->(form)list->bool) (q:form)
                    (X:(form)list) \/
                    (MEM:form->(form)list->bool) (Not (q:form))
                    (X:(form)list))
           ==> (?(M:(form)list).
                    (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (X:(form)list) SUBLIST (M:(form)list)))
          ==> (?(M:(form)list).
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (M:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (M:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (X':(form)list) SUBLIST (M:(form)list)) [89]
            by MIZ3_HOL_BRANCHES ["cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 2 (ANTS_TAC),69,68,73,72,71,76,75,82,88;
        qed
          by MIZ3_HOL_BRANCHES ["P"; "cons'"; "subf'"; "uniq"; "sub1"; "sub2"; "uniq"; "L'"] 1 (HYP_TAC "P: +" (SPECL [parse_term "L':form list"; parse_term "X:form list"])),66,69,68,73,72,71,76,75,89;
      qed
        by MIZ3_HOL_BRANCHES ["P"; "cons'"; "subf'"; "uniq"; "sub1"; "sub2"] 1 (DESTRUCT_TAC "@L'. uniq L'" (SPEC (parse_term "p:form") SUBFORMULA_LIST)),66,69,68,73,72,71,74;
    qed by MIZ3_HOL_BRANCHES ["P"; "cons'"; "subf'"] 1 (DESTRUCT_TAC "@X. uniq sub1 sub2"
  (ISPEC (parse_term "X':form list") EXISTS_NOREPETITION)),66,69,68,70;
  qed
    by MIZ3_HOL_BRANCHES ["P"] 1 (INTRO_TAC "![X']; cons' subf'"),66,67;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!L X. CONSISTENT X /\\ NOREPETITION X /\\\n           (!q. MEM q X ==> q SUBSENTENCE p) /\\\n           (!q. MEM q L ==> q SUBFORMULA p) /\\\n           (!q. q SUBFORMULA p ==> MEM q L \\/ MEM q X \\/ MEM (Not q) X)\n           ==> ?M. MAXIMAL_CONSISTENT p M /\\\n                   (!q. MEM q M ==> q SUBSENTENCE p) /\\\n                   X SUBLIST M")
  (LABEL_TAC "P")),64,65;
|miz}));;

let NONEMPTY_MAXIMAL_CONSISTENT = Miz3_inline.prove
 (`!p. ~ |-- p
       ==> ?M. MAXIMAL_CONSISTENT p M /\
               MEM (Not p) M /\
               (!q. MEM q M ==> q SUBSENTENCE p)`,
  ("@binding:GL/completeness.ml:547:4:NONEMPTY_MAXIMAL_CONSISTENT:0", {miz|!(p:form).
    ~(|-- :form->bool) (p:form)
    ==> (?(M:(form)list).
             (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (M:(form)list) /\
             (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                  ==> (q:form) SUBSENTENCE (p:form))) [1]
proof
  let p be form;
  assume ~(|-- :form->bool) (p:form) [2];
  ~(|-- :form->bool) (Not Not (p:form)) [3]
    by MIZ3_HOL_CONTEXT ["p"] (ASM_MESON_TAC [GL_DOUBLENEG_CL]),2;
  (CONSISTENT:(form)list->bool) [Not (p:form)] [4]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [CONSISTENT_SING]),2,3;
  !(q:form).
      (MEM:form->(form)list->bool) (q:form) [Not (p:form)]
      ==> (q:form) SUBSENTENCE (p:form) [5]
  proof
    let q be form;
    (q:form) = Not (p:form) ==> (q:form) SUBSENTENCE (p:form) [6]
    proof
      assume (q:form) = Not (p:form) [7];
      Not (p:form) SUBSENTENCE (p:form) [8]
        by MIZ3_HOL_CONTEXT ["p"] (MESON_TAC [SUBFORMULA_IMP_NEG_SUBSENTENCE; SUBFORMULA_REFL]),2;
    qed
      by MIZ3_HOL_BRANCHES ["p"; ""] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),2,7,8;
  qed by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [MEM]),2,6;
  (CONSISTENT:(form)list->bool) [Not (p:form)] /\
  (!(q:form).
       (MEM:form->(form)list->bool) (q:form) [Not (p:form)]
       ==> (q:form) SUBSENTENCE (p:form)) [9]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,4,5;
  !(M:(form)list).
      [Not (p:form)] SUBLIST (M:(form)list)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (M:(form)list)
      ==> (?(M:(form)list).
               (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (M:(form)list) /\
               (MEM:form->(form)list->bool) (Not (p:form))
               (M:(form)list) /\
               (!(q:form).
                    (MEM:form->(form)list->bool) (q:form)
                    (M:(form)list)
                    ==> (q:form) SUBSENTENCE (p:form))) [10]
  proof
    let M be (form)list;
    assume [Not (p:form)] SUBLIST (M:(form)list) [11];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [12];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) [13];
    (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [14]
      by MIZ3_HOL_CONTEXT ["p"; ""; ""; ""] (ASM_MESON_TAC [SUBLIST; MEM]),2,13,12,11;
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (M:(form)list) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (M:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) [15]
      by MIZ3_HOL_BRANCHES ["p"; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,13,12,11,14;
  qed
    by MIZ3_HOL_BRANCHES ["p"; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:form list")),2,13,12,11,15;
  (?(M:(form)list).
       (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (M:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (M:(form)list)
            ==> (q:form) SUBSENTENCE (p:form)) /\
       [Not (p:form)] SUBLIST (M:(form)list))
  ==> (?(M:(form)list).
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) /\
           (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))) [16]
    by MIZ3_HOL_BRANCHES ["p"] 1 (STRIP_TAC),2,10;
  ((CONSISTENT:(form)list->bool) [Not (p:form)] /\
   (!(q:form).
        (MEM:form->(form)list->bool) (q:form) [Not (p:form)]
        ==> (q:form) SUBSENTENCE (p:form))
   ==> (?(M:(form)list).
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            [Not (p:form)] SUBLIST (M:(form)list)))
  ==> (?(M:(form)list).
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) /\
           (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))) [17]
    by MIZ3_HOL_BRANCHES ["p"] 2 (ANTS_TAC),2,9,16;
qed by MIZ3_HOL_BRANCHES ["p"] 1 (MP_TAC
  (SPECL [parse_term "p:form"; parse_term "[Not p]"]
     EXTEND_MAXIMAL_CONSISTENT)),2,17;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Accessibility lemma.                                                      *)
(* ------------------------------------------------------------------------- *)

let GL_STANDARD_REL = new_definition
  `GL_STANDARD_REL p w x <=>
   MAXIMAL_CONSISTENT p w /\ (!q. MEM q w ==> q SUBSENTENCE p) /\
   MAXIMAL_CONSISTENT p x /\ (!q. MEM q x ==> q SUBSENTENCE p) /\
   (!B. MEM (Box B) w ==> MEM (Box B) x /\ MEM B x) /\
   (?E. MEM (Box E) x /\ MEM (Not (Box E)) w)`;;

let ITF_MAXIMAL_CONSISTENT = Miz3_inline.prove
 (`!p. ~ |-- p
       ==> ITF ({M | MAXIMAL_CONSISTENT p M /\
                     (!q. MEM q M ==> q SUBSENTENCE p)},
                GL_STANDARD_REL p)`,
  ("@binding:GL/completeness.ml:576:4:ITF_MAXIMAL_CONSISTENT:0", {miz|!(p:form).
    ~(|-- :form->bool) (p:form)
    ==> (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
        ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                           (p:form)
                           (M:(form)list) /\
                           (!(q:form).
                                (MEM:form->(form)list->bool) (q:form)
                                (M:(form)list)
                                ==> (q:form) SUBSENTENCE (p:form))},
         (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)) [1]
proof
  let p be form;
  assume ~(|-- :form->bool) (p:form) [2];
  ?(x:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (x:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (x:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) [3]
    by MIZ3_HOL_CONTEXT ["p"] (ASM_MESON_TAC [NONEMPTY_MAXIMAL_CONSISTENT]),2;
  ~({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                      (p:form)
                      (M:(form)list) /\
                      (!(q:form).
                           (MEM:form->(form)list->bool) (q:form)
                           (M:(form)list)
                           ==> (q:form) SUBSENTENCE (p:form))} =
    {}) [4]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]),2,3;
  !(x:(form)list) (y:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (x:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (x:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (y:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (y:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (x:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (y:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (y:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (y:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (x:(form)list))
      ==> ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (x:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (x:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (y:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (y:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) [5]
    by MIZ3_HOL_CONTEXT ["p"] (MESON_TAC []),2;
  (((!) :((form)list->bool)->bool)
   (\(x :(form)list).
    (((!) :((form)list->bool)->bool)
     (\(y :(form)list).
      ((((==>) :bool->bool->bool)
        ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
           (p :form)) (x :(form)list)) (y :(form)list)))
       ((((/\) :bool->bool->bool)
         ((((IN) :(form)list->((form)list->bool)->bool)
           (x :(form)list))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list))))))))
        ((((IN) :(form)list->((form)list->bool)->bool) (y :(form)list))
         ((GSPEC :((form)list->bool)->(form)list->bool)
          (\(v :(form)list).
           (((?) :((form)list->bool)->bool)
            (\(M :(form)list).
             ((((SETSPEC :(form)list->bool->(form)list->bool)
                (v :(form)list))
               ((((/\) :bool->bool->bool)
                 (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                   (p :form)) (M :(form)list)))
                (((!) :(form->bool)->bool)
                 (\(q :form).
                  ((((==>) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (q :form))
                     (M :(form)list)))
                   ((((SUBSENTENCE) :form->form->bool) (q :form))
                    (p :form))))))) (M :(form)list))))))))))))) [6]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [GL_STANDARD_REL; IN_ELIM_THM]),2,5;
  !(q:form).
      (q:form) SUBSENTENCE (p:form)
      ==> (q:form) SUBFORMULA (p:form) \/
          (q:form) IN
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((Not):form->form)
          {(q:form) | (q:form) SUBFORMULA (p:form)} [7]
  proof
    let q be form;
    (q:form) SUBFORMULA (p:form)
    ==> (q:form) SUBFORMULA (p:form) \/
        (q:form) IN
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Not):form->form)
        {(q:form) | (q:form) SUBFORMULA (p:form)} [8]
    proof
      assume (q:form) SUBFORMULA (p:form) [9];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),9;
    !(p':form).
        (p':form) SUBFORMULA (p:form)
        ==> Not (p':form) SUBFORMULA (p:form) \/
            Not (p':form) IN
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((Not):form->form)
            {(q:form) | (q:form) SUBFORMULA (p:form)} [10]
    proof
      let p' be form;
      assume (p':form) SUBFORMULA (p:form) [11];
      (p':form) IN {(q:form) | (q:form) SUBFORMULA (p:form)} [12]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),11;
      Not (p':form) IN
      (IMAGE:(form->form)->(form->bool)->form->bool) ((Not):form->form)
      {(q:form) | (q:form) SUBFORMULA (p:form)} [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FUN_IN_IMAGE),11,12;
      Not (p':form) SUBFORMULA (p:form) \/
      Not (p':form) IN
      (IMAGE:(form->form)->(form->bool)->form->bool) ((Not):form->form)
      {(q:form) | (q:form) SUBFORMULA (p:form)} [14]
        by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),11,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,14;
    (q:form) SUBFORMULA (p:form) \/
    (?(p':form).
         (q:form) = Not (p':form) /\ (p':form) SUBFORMULA (p:form))
    ==> (q:form) SUBFORMULA (p:form) \/
        (q:form) IN
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Not):form->form)
        {(q:form) | (q:form) SUBFORMULA (p:form)} [15]
      by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN STRUCT_CASES_TAC),8,10;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBSENTENCE_CASES]),15;
  ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))
       ((((IN) :form->(form->bool)->bool) (q :form))
        ((((UNION) :(form->bool)->(form->bool)->form->bool)
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(q :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((SUBFORMULA) :form->form->bool) (q :form))
                 (p :form))) (q :form)))))))
         (((IMAGE :(form->form)->(form->bool)->form->bool)
           ((Not) :form->form))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(q :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((SUBFORMULA) :form->form->bool) (q :form))
                 (p :form))) (q :form)))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(q :form).
       ((((==>) :bool->bool->bool)
         ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
        ((((IN) :form->(form->bool)->bool) (q :form))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(q :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((SUBSENTENCE) :form->form->bool) (q :form))
                (p :form))) (q :form)))))))))))
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
       ((((IN) :form->(form->bool)->bool)
         (((Not) :form->form) (q :form)))
        ((GSPEC :(form->bool)->form->bool)
         (\(v :form).
          (((?) :(form->bool)->bool)
           (\(q :form).
            ((((SETSPEC :form->bool->form->bool) (v :form))
              ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))
             (q :form)))))))))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM; SUBSENTENCE_RULES]),7;
  ((((=) :(form->bool)->(form->bool)->bool)
    ((GSPEC :(form->bool)->form->bool)
     (\(v :form).
      (((?) :(form->bool)->bool)
       (\(q :form).
        ((((SETSPEC :form->bool->form->bool) (v :form))
          ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))
         (q :form)))))))
   ((((UNION) :(form->bool)->(form->bool)->form->bool)
     ((GSPEC :(form->bool)->form->bool)
      (\(v :form).
       (((?) :(form->bool)->bool)
        (\(q :form).
         ((((SETSPEC :form->bool->form->bool) (v :form))
           ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
          (q :form)))))))
    (((IMAGE :(form->form)->(form->bool)->form->bool)
      ((Not) :form->form))
     ((GSPEC :(form->bool)->form->bool)
      (\(v :form).
       (((?) :(form->bool)->bool)
        (\(q :form).
         ((((SETSPEC :form->bool->form->bool) (v :form))
           ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
          (q :form))))))))) [17] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM SUBSET_ANTISYM_EQ;
  SUBSET;
  FORALL_IN_UNION;
  FORALL_IN_GSPEC;
  FORALL_IN_IMAGE]),16;
  (FINITE:(form->bool)->bool) {(q:form) | (q:form) SUBFORMULA (p:form)} [18]
    from REWRITE_TAC [FINITE_SUBFORMULA];
  (FINITE:(form->bool)->bool)
  ((IMAGE:(form->form)->(form->bool)->form->bool) ((Not):form->form)
  {(q:form) | (q:form) SUBFORMULA (p:form)}) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_IMAGE),18;
  ((FINITE :(form->bool)->bool)
   ((((UNION) :(form->bool)->(form->bool)->form->bool)
     ((GSPEC :(form->bool)->form->bool)
      (\(v :form).
       (((?) :(form->bool)->bool)
        (\(q :form).
         ((((SETSPEC :form->bool->form->bool) (v :form))
           ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
          (q :form)))))))
    (((IMAGE :(form->form)->(form->bool)->form->bool)
      ((Not) :form->form))
     ((GSPEC :(form->bool)->form->bool)
      (\(v :form).
       (((?) :(form->bool)->bool)
        (\(q :form).
         ((((SETSPEC :form->bool->form->bool) (v :form))
           ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
          (q :form))))))))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_UNION; FINITE_SUBFORMULA]),19;
  (FINITE:(form->bool)->bool)
  {(q:form) | (q:form) SUBSENTENCE (p:form)} [21] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "{q | q SUBSENTENCE p} =\n       {q | q SUBFORMULA p} UNION IMAGE (Not) {q | q SUBFORMULA p}")
  SUBST1_TAC),17,20;
  (FINITE:((form)list->bool)->bool)
  {(l:(form)list) | (NOREPETITION:(form)list->bool) (l:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (l:(form)list)
                         ==> (q:form) IN
                             {(q:form) | (q:form) SUBSENTENCE (p:form)})} [22]
    by MIZ3_HOL_BRANCHES ["p"] 1 (MATCH_MP_TAC FINITE_NOREPETITION),2,21;
  !(x:(form)list).
      ((CONSISTENT:(form)list->bool) (x:(form)list) /\
       (NOREPETITION:(form)list->bool) (x:(form)list) /\
       (!(q:form).
            (q:form) SUBFORMULA (p:form)
            ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list) \/
                (MEM:form->(form)list->bool) (Not (q:form))
                (x:(form)list))) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (x:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> (NOREPETITION:(form)list->bool) (x:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (x:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) [23]
  proof
    let x be (form)list;
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (x:(form)list)
         ==> (q:form) SUBSENTENCE (p:form))
    ==> (!(q:form).
             (q:form) SUBFORMULA (p:form)
             ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list) \/
                 (MEM:form->(form)list->bool) (Not (q:form))
                 (x:(form)list))
    ==> (NOREPETITION:(form)list->bool) (x:(form)list)
    ==> (CONSISTENT:(form)list->bool) (x:(form)list)
    ==> (NOREPETITION:(form)list->bool) (x:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (x:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) [24]
    proof
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (x:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [25];
      assume !(q:form).
                 (q:form) SUBFORMULA (p:form)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (x:(form)list) \/
                     (MEM:form->(form)list->bool) (Not (q:form))
                     (x:(form)list) [26];
      assume (NOREPETITION:(form)list->bool) (x:(form)list) [27];
      assume (CONSISTENT:(form)list->bool) (x:(form)list) [28];
    qed
      by MIZ3_HOL_CONTEXT ["p"; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,28,27,26,25;
  qed by MIZ3_HOL_BRANCHES ["p"] 1 (STRIP_TAC),2,24;
  {(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form))} SUBSET
  {(l:(form)list) | (NOREPETITION:(form)list->bool) (l:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (l:(form)list)
                         ==> (q:form) IN
                             {(q:form) | (q:form) SUBSENTENCE (p:form)})} [29]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; MAXIMAL_CONSISTENT]),2,23;
  ((((/\) :bool->bool->bool)
    ((FINITE :((form)list->bool)->bool)
     ((GSPEC :((form)list->bool)->(form)list->bool)
      (\(v :(form)list).
       (((?) :((form)list->bool)->bool)
        (\(l :(form)list).
         ((((SETSPEC :(form)list->bool->(form)list->bool)
            (v :(form)list))
           ((((/\) :bool->bool->bool)
             ((NOREPETITION :(form)list->bool) (l :(form)list)))
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((==>) :bool->bool->bool)
                (((MEM :form->(form)list->bool) (q :form))
                 (l :(form)list)))
               ((((IN) :form->(form->bool)->bool) (q :form))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((SUBSENTENCE) :form->form->bool) (q :form))
                       (p :form))) (q :form))))))))))))
          (l :(form)list))))))))
   ((((SUBSET) :((form)list->bool)->((form)list->bool)->bool)
     ((GSPEC :((form)list->bool)->(form)list->bool)
      (\(v :(form)list).
       (((?) :((form)list->bool)->bool)
        (\(M :(form)list).
         ((((SETSPEC :(form)list->bool->(form)list->bool)
            (v :(form)list))
           ((((/\) :bool->bool->bool)
             (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
              (M :(form)list)))
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((==>) :bool->bool->bool)
                (((MEM :form->(form)list->bool) (q :form))
                 (M :(form)list)))
               ((((SUBSENTENCE) :form->form->bool) (q :form))
                (p :form))))))) (M :(form)list)))))))
    ((GSPEC :((form)list->bool)->(form)list->bool)
     (\(v :(form)list).
      (((?) :((form)list->bool)->bool)
       (\(l :(form)list).
        ((((SETSPEC :(form)list->bool->(form)list->bool)
           (v :(form)list))
          ((((/\) :bool->bool->bool)
            ((NOREPETITION :(form)list->bool) (l :(form)list)))
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((==>) :bool->bool->bool)
               (((MEM :form->(form)list->bool) (q :form))
                (l :(form)list)))
              ((((IN) :form->(form->bool)->bool) (q :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((SUBSENTENCE) :form->form->bool) (q :form))
                      (p :form))) (q :form)))))))))))) (l :(form)list)))))))) [30]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,22,29;
  ?(t:(form)list->bool).
      (FINITE:((form)list->bool)->bool) (t:(form)list->bool) /\
      {(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))} SUBSET
      (t:(form)list->bool) [31]
    by MIZ3_HOL_BRANCHES ["p"] 1 (EXISTS_TAC
  (parse_term
     "{l | NOREPETITION l /\\\n           !q. MEM q l ==> q IN {q | q SUBSENTENCE p}}")),2,30;
  (FINITE:((form)list->bool)->bool)
  {(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (M:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (M:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form))} [32]
    by MIZ3_HOL_BRANCHES ["p"] 1 (MATCH_MP_TAC FINITE_SUBSET),2,31;
  !(M:(form)list).
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (M:(form)list)
      ==> ~((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (M:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (M:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (M:(form)list)) /\
            (?(E:form).
                 (MEM:form->(form)list->bool) (Box (E:form))
                 (M:(form)list) /\
                 (MEM:form->(form)list->bool) (Not Box (E:form))
                 (M:(form)list))) [33]
  proof
    let M be (form)list;
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [34];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) [35];
    !(E:form).
        (MEM:form->(form)list->bool) (Not Box (E:form)) (M:(form)list)
        ==> (MEM:form->(form)list->bool) (Box (E:form)) (M:(form)list)
        ==> (F:bool) [36]
    proof
      let E be form;
      assume (MEM:form->(form)list->bool) (Not Box (E:form))
             (M:(form)list) [37];
      assume (MEM:form->(form)list->bool) (Box (E:form)) (M:(form)list) [38];
      ?(p:form).
          (MEM:form->(form)list->bool) (p:form) (M:(form)list) /\
          (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [39]
        by MIZ3_HOL_CONTEXT ["p"; "M"; "sub"; "E1"; "E2"] (ASM_MESON_TAC []),2,35,34,38,37;
      ~(CONSISTENT:(form)list->bool) (M:(form)list) [40]
        by MIZ3_HOL_BRANCHES ["p"; "M"; "sub"; "E1"; "E2"] 1 (MATCH_MP_TAC CONSISTENT_NC),2,35,34,38,37,39;
    qed by MIZ3_HOL_BRANCHES ["p"; "M"; "sub"; "E1"; "E2"] 1 (SUBGOAL_THEN (parse_term "~ CONSISTENT M")
  (fun th -> ASM_MESON_TAC [th; MAXIMAL_CONSISTENT])),2,35,34,38,37,40;
    ~((!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (M:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (M:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (M:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (M:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (M:(form)list))) [41]
      by MIZ3_HOL_BRANCHES ["p"; "M"; "sub"] 1 (INTRO_TAC "_ (@E. E1 E2)"),2,35,34,36;
  qed
    by MIZ3_HOL_BRANCHES ["p"; "M"; "sub"] 1 (ASM_REWRITE_TAC []),2,35,34,41;
  !(M:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (M:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> ~((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (M:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (M:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (M:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (M:(form)list)) /\
            (?(E:form).
                 (MEM:form->(form)list->bool) (Box (E:form))
                 (M:(form)list) /\
                 (MEM:form->(form)list->bool) (Not Box (E:form))
                 (M:(form)list))) [42]
    by MIZ3_HOL_BRANCHES ["p"] 1 (INTRO_TAC "!M; M sub"),2,33;
  !(x:(form)list).
      (x:(form)list) IN
      {(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))}
      ==> ~(GL_STANDARD_REL:form->(form)list->(form)list->bool)
           (p:form)
           (x:(form)list)
           (x:(form)list) [43]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [FORALL_IN_GSPEC; GL_STANDARD_REL]),2,42;
  !(y:(form)list) (z:(form)list) (x:(form)list).
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (z:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (z:(form)list)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (y:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (y:(form)list)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (x:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (x:(form)list)
      ==> ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (x:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (x:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (y:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (y:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (!(B:form).
                (MEM:form->(form)list->bool) (Box (B:form))
                (x:(form)list)
                ==> (MEM:form->(form)list->bool) (Box (B:form))
                    (y:(form)list) /\
                    (MEM:form->(form)list->bool) (B:form)
                    (y:(form)list)) /\
           (?(E:form).
                (MEM:form->(form)list->bool) (Box (E:form))
                (y:(form)list) /\
                (MEM:form->(form)list->bool) (Not Box (E:form))
                (x:(form)list))) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (y:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (y:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (z:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (z:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (y:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (z:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
          (?(E:form).
               (MEM:form->(form)list->bool) (Box (E:form))
               (z:(form)list) /\
               (MEM:form->(form)list->bool) (Not Box (E:form))
               (y:(form)list))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (x:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (x:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (z:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (z:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (x:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (z:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
          (?(E:form).
               (MEM:form->(form)list->bool) (Box (E:form))
               (z:(form)list) /\
               (MEM:form->(form)list->bool) (Not Box (E:form))
               (x:(form)list)) [44]
  proof
    let y z x be (form)list;
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (z:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [45];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (z:(form)list) [46];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (y:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [47];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (y:(form)list) [48];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (x:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [49];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (x:(form)list) [50];
    ((!(B:form).
          (MEM:form->(form)list->bool) (Box (B:form)) (x:(form)list)
          ==> (MEM:form->(form)list->bool) (Box (B:form))
              (y:(form)list) /\
              (MEM:form->(form)list->bool) (B:form) (y:(form)list)) /\
     (?(E:form).
          (MEM:form->(form)list->bool) (Box (E:form)) (y:(form)list) /\
          (MEM:form->(form)list->bool) (Not Box (E:form))
          (x:(form)list))) /\
    (!(B:form).
         (MEM:form->(form)list->bool) (Box (B:form)) (y:(form)list)
         ==> (MEM:form->(form)list->bool) (Box (B:form)) (z:(form)list) /\
             (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
    (?(E:form).
         (MEM:form->(form)list->bool) (Box (E:form)) (z:(form)list) /\
         (MEM:form->(form)list->bool) (Not Box (E:form)) (y:(form)list))
    ==> (!(B:form).
             (MEM:form->(form)list->bool) (Box (B:form)) (x:(form)list)
             ==> (MEM:form->(form)list->bool) (Box (B:form))
                 (z:(form)list) /\
                 (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
        (?(E:form).
             (MEM:form->(form)list->bool) (Box (E:form)) (z:(form)list) /\
             (MEM:form->(form)list->bool) (Not Box (E:form))
             (x:(form)list)) [51]
      by MIZ3_HOL_CONTEXT ["p"; "x1"; "x2"; "y1"; "y2"; "z1"; "z2"] (ASM_MESON_TAC []),2,50,49,48,47,46,45;
  qed
    by MIZ3_HOL_BRANCHES ["p"; "x1"; "x2"; "y1"; "y2"; "z1"; "z2"] 1 (ASM_REWRITE_TAC []),2,50,49,48,47,46,45,51;
  !(x:(form)list) (y:(form)list) (z:(form)list).
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (x:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (x:(form)list)
            ==> (q:form) SUBSENTENCE (p:form))) /\
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (y:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (y:(form)list)
            ==> (q:form) SUBSENTENCE (p:form))) /\
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (z:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (z:(form)list)
            ==> (q:form) SUBSENTENCE (p:form))) /\
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (x:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (x:(form)list)
            ==> (q:form) SUBSENTENCE (p:form)) /\
       (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (y:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (y:(form)list)
            ==> (q:form) SUBSENTENCE (p:form)) /\
       (!(B:form).
            (MEM:form->(form)list->bool) (Box (B:form)) (x:(form)list)
            ==> (MEM:form->(form)list->bool) (Box (B:form))
                (y:(form)list) /\
                (MEM:form->(form)list->bool) (B:form) (y:(form)list)) /\
       (?(E:form).
            (MEM:form->(form)list->bool) (Box (E:form)) (y:(form)list) /\
            (MEM:form->(form)list->bool) (Not Box (E:form))
            (x:(form)list))) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (y:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (y:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (z:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (z:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (y:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (z:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (z:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (y:(form)list))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (x:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (x:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (z:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (z:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (x:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (z:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form) (z:(form)list)) /\
          (?(E:form).
               (MEM:form->(form)list->bool) (Box (E:form))
               (z:(form)list) /\
               (MEM:form->(form)list->bool) (Not Box (E:form))
               (x:(form)list)) [52]
    by MIZ3_HOL_BRANCHES ["p"] 1 (INTRO_TAC "!x y z; (x1 x2) (y1 y2) (z1 z2) +"),2,44;
  (((!) :((form)list->bool)->bool)
   (\(x :(form)list).
    (((!) :((form)list->bool)->bool)
     (\(y :(form)list).
      (((!) :((form)list->bool)->bool)
       (\(z :(form)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :(form)list->((form)list->bool)->bool)
              (x :(form)list))
             ((GSPEC :((form)list->bool)->(form)list->bool)
              (\(v :(form)list).
               (((?) :((form)list->bool)->bool)
                (\(M :(form)list).
                 ((((SETSPEC :(form)list->bool->(form)list->bool)
                    (v :(form)list))
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (M :(form)list)))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((==>) :bool->bool->bool)
                        (((MEM :form->(form)list->bool) (q :form))
                         (M :(form)list)))
                       ((((SUBSENTENCE) :form->form->bool) (q :form))
                        (p :form))))))) (M :(form)list))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :(form)list->((form)list->bool)->bool)
               (y :(form)list))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :(form)list->((form)list->bool)->bool)
                (z :(form)list))
               ((GSPEC :((form)list->bool)->(form)list->bool)
                (\(v :(form)list).
                 (((?) :((form)list->bool)->bool)
                  (\(M :(form)list).
                   ((((SETSPEC :(form)list->bool->(form)list->bool)
                      (v :(form)list))
                     ((((/\) :bool->bool->bool)
                       (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                         (p :form)) (M :(form)list)))
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (M :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))) (M :(form)list))))))))
             ((((/\) :bool->bool->bool)
               ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                  (p :form)) (x :(form)list)) (y :(form)list)))
              ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                 (p :form)) (y :(form)list)) (z :(form)list)))))))
         ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
            (p :form)) (x :(form)list)) (z :(form)list))))))))) [53]
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [IN_ELIM_THM; GL_STANDARD_REL]),2,52;
  ((((/\) :bool->bool->bool)
    (((!) :((form)list->bool)->bool)
     (\(x :(form)list).
      ((((==>) :bool->bool->bool)
        ((((IN) :(form)list->((form)list->bool)->bool) (x :(form)list))
         ((GSPEC :((form)list->bool)->(form)list->bool)
          (\(v :(form)list).
           (((?) :((form)list->bool)->bool)
            (\(M :(form)list).
             ((((SETSPEC :(form)list->bool->(form)list->bool)
                (v :(form)list))
               ((((/\) :bool->bool->bool)
                 (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                   (p :form)) (M :(form)list)))
                (((!) :(form->bool)->bool)
                 (\(q :form).
                  ((((==>) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (q :form))
                     (M :(form)list)))
                   ((((SUBSENTENCE) :form->form->bool) (q :form))
                    (p :form))))))) (M :(form)list))))))))
       (((~) :bool->bool)
        ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
           (p :form)) (x :(form)list)) (x :(form)list)))))))
   (((!) :((form)list->bool)->bool)
    (\(x :(form)list).
     (((!) :((form)list->bool)->bool)
      (\(y :(form)list).
       (((!) :((form)list->bool)->bool)
        (\(z :(form)list).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :(form)list->((form)list->bool)->bool)
               (x :(form)list))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :(form)list->((form)list->bool)->bool)
                (y :(form)list))
               ((GSPEC :((form)list->bool)->(form)list->bool)
                (\(v :(form)list).
                 (((?) :((form)list->bool)->bool)
                  (\(M :(form)list).
                   ((((SETSPEC :(form)list->bool->(form)list->bool)
                      (v :(form)list))
                     ((((/\) :bool->bool->bool)
                       (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                         (p :form)) (M :(form)list)))
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (M :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))) (M :(form)list))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(form)list->((form)list->bool)->bool)
                 (z :(form)list))
                ((GSPEC :((form)list->bool)->(form)list->bool)
                 (\(v :(form)list).
                  (((?) :((form)list->bool)->bool)
                   (\(M :(form)list).
                    ((((SETSPEC :(form)list->bool->(form)list->bool)
                       (v :(form)list))
                      ((((/\) :bool->bool->bool)
                        (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                          (p :form)) (M :(form)list)))
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (M :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))) (M :(form)list))))))))
              ((((/\) :bool->bool->bool)
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (x :(form)list)) (y :(form)list)))
               ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                  (p :form)) (y :(form)list)) (z :(form)list)))))))
          ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
             (p :form)) (x :(form)list)) (z :(form)list)))))))))) [54]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,43,53;
  ((((/\) :bool->bool->bool)
    ((FINITE :((form)list->bool)->bool)
     ((GSPEC :((form)list->bool)->(form)list->bool)
      (\(v :(form)list).
       (((?) :((form)list->bool)->bool)
        (\(M :(form)list).
         ((((SETSPEC :(form)list->bool->(form)list->bool)
            (v :(form)list))
           ((((/\) :bool->bool->bool)
             (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
              (M :(form)list)))
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((==>) :bool->bool->bool)
                (((MEM :form->(form)list->bool) (q :form))
                 (M :(form)list)))
               ((((SUBSENTENCE) :form->form->bool) (q :form))
                (p :form))))))) (M :(form)list))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((form)list->bool)->bool)
      (\(x :(form)list).
       ((((==>) :bool->bool->bool)
         ((((IN) :(form)list->((form)list->bool)->bool)
           (x :(form)list))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list))))))))
        (((~) :bool->bool)
         ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
            (p :form)) (x :(form)list)) (x :(form)list)))))))
    (((!) :((form)list->bool)->bool)
     (\(x :(form)list).
      (((!) :((form)list->bool)->bool)
       (\(y :(form)list).
        (((!) :((form)list->bool)->bool)
         (\(z :(form)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :(form)list->((form)list->bool)->bool)
                (x :(form)list))
               ((GSPEC :((form)list->bool)->(form)list->bool)
                (\(v :(form)list).
                 (((?) :((form)list->bool)->bool)
                  (\(M :(form)list).
                   ((((SETSPEC :(form)list->bool->(form)list->bool)
                      (v :(form)list))
                     ((((/\) :bool->bool->bool)
                       (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                         (p :form)) (M :(form)list)))
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (M :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))) (M :(form)list))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(form)list->((form)list->bool)->bool)
                 (y :(form)list))
                ((GSPEC :((form)list->bool)->(form)list->bool)
                 (\(v :(form)list).
                  (((?) :((form)list->bool)->bool)
                   (\(M :(form)list).
                    ((((SETSPEC :(form)list->bool->(form)list->bool)
                       (v :(form)list))
                      ((((/\) :bool->bool->bool)
                        (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                          (p :form)) (M :(form)list)))
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (M :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))) (M :(form)list))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :(form)list->((form)list->bool)->bool)
                  (z :(form)list))
                 ((GSPEC :((form)list->bool)->(form)list->bool)
                  (\(v :(form)list).
                   (((?) :((form)list->bool)->bool)
                    (\(M :(form)list).
                     ((((SETSPEC :(form)list->bool->(form)list->bool)
                        (v :(form)list))
                       ((((/\) :bool->bool->bool)
                         (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                           (p :form)) (M :(form)list)))
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((((==>) :bool->bool->bool)
                            (((MEM :form->(form)list->bool) (q :form))
                             (M :(form)list)))
                           ((((SUBSENTENCE) :form->form->bool)
                             (q :form)) (p :form)))))))
                      (M :(form)list))))))))
               ((((/\) :bool->bool->bool)
                 ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                    (p :form)) (x :(form)list)) (y :(form)list)))
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (y :(form)list)) (z :(form)list)))))))
           ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form)) (x :(form)list)) (z :(form)list))))))))))) [55]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,32,54;
  ((((/\) :bool->bool->bool)
    (((!) :((form)list->bool)->bool)
     (\(x :(form)list).
      (((!) :((form)list->bool)->bool)
       (\(y :(form)list).
        ((((==>) :bool->bool->bool)
          ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
             (p :form)) (x :(form)list)) (y :(form)list)))
         ((((/\) :bool->bool->bool)
           ((((IN) :(form)list->((form)list->bool)->bool)
             (x :(form)list))
            ((GSPEC :((form)list->bool)->(form)list->bool)
             (\(v :(form)list).
              (((?) :((form)list->bool)->bool)
               (\(M :(form)list).
                ((((SETSPEC :(form)list->bool->(form)list->bool)
                   (v :(form)list))
                  ((((/\) :bool->bool->bool)
                    (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                      (p :form)) (M :(form)list)))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((==>) :bool->bool->bool)
                       (((MEM :form->(form)list->bool) (q :form))
                        (M :(form)list)))
                      ((((SUBSENTENCE) :form->form->bool) (q :form))
                       (p :form))))))) (M :(form)list))))))))
          ((((IN) :(form)list->((form)list->bool)->bool)
            (y :(form)list))
           ((GSPEC :((form)list->bool)->(form)list->bool)
            (\(v :(form)list).
             (((?) :((form)list->bool)->bool)
              (\(M :(form)list).
               ((((SETSPEC :(form)list->bool->(form)list->bool)
                  (v :(form)list))
                 ((((/\) :bool->bool->bool)
                   (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                     (p :form)) (M :(form)list)))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((==>) :bool->bool->bool)
                      (((MEM :form->(form)list->bool) (q :form))
                       (M :(form)list)))
                     ((((SUBSENTENCE) :form->form->bool) (q :form))
                      (p :form))))))) (M :(form)list))))))))))))))
   ((((/\) :bool->bool->bool)
     ((FINITE :((form)list->bool)->bool)
      ((GSPEC :((form)list->bool)->(form)list->bool)
       (\(v :(form)list).
        (((?) :((form)list->bool)->bool)
         (\(M :(form)list).
          ((((SETSPEC :(form)list->bool->(form)list->bool)
             (v :(form)list))
            ((((/\) :bool->bool->bool)
              (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
               (M :(form)list)))
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((==>) :bool->bool->bool)
                 (((MEM :form->(form)list->bool) (q :form))
                  (M :(form)list)))
                ((((SUBSENTENCE) :form->form->bool) (q :form))
                 (p :form))))))) (M :(form)list))))))))
    ((((/\) :bool->bool->bool)
      (((!) :((form)list->bool)->bool)
       (\(x :(form)list).
        ((((==>) :bool->bool->bool)
          ((((IN) :(form)list->((form)list->bool)->bool)
            (x :(form)list))
           ((GSPEC :((form)list->bool)->(form)list->bool)
            (\(v :(form)list).
             (((?) :((form)list->bool)->bool)
              (\(M :(form)list).
               ((((SETSPEC :(form)list->bool->(form)list->bool)
                  (v :(form)list))
                 ((((/\) :bool->bool->bool)
                   (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                     (p :form)) (M :(form)list)))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((==>) :bool->bool->bool)
                      (((MEM :form->(form)list->bool) (q :form))
                       (M :(form)list)))
                     ((((SUBSENTENCE) :form->form->bool) (q :form))
                      (p :form))))))) (M :(form)list))))))))
         (((~) :bool->bool)
          ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
             (p :form)) (x :(form)list)) (x :(form)list)))))))
     (((!) :((form)list->bool)->bool)
      (\(x :(form)list).
       (((!) :((form)list->bool)->bool)
        (\(y :(form)list).
         (((!) :((form)list->bool)->bool)
          (\(z :(form)list).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((IN) :(form)list->((form)list->bool)->bool)
                 (x :(form)list))
                ((GSPEC :((form)list->bool)->(form)list->bool)
                 (\(v :(form)list).
                  (((?) :((form)list->bool)->bool)
                   (\(M :(form)list).
                    ((((SETSPEC :(form)list->bool->(form)list->bool)
                       (v :(form)list))
                      ((((/\) :bool->bool->bool)
                        (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                          (p :form)) (M :(form)list)))
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (M :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))) (M :(form)list))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :(form)list->((form)list->bool)->bool)
                  (y :(form)list))
                 ((GSPEC :((form)list->bool)->(form)list->bool)
                  (\(v :(form)list).
                   (((?) :((form)list->bool)->bool)
                    (\(M :(form)list).
                     ((((SETSPEC :(form)list->bool->(form)list->bool)
                        (v :(form)list))
                       ((((/\) :bool->bool->bool)
                         (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                           (p :form)) (M :(form)list)))
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((((==>) :bool->bool->bool)
                            (((MEM :form->(form)list->bool) (q :form))
                             (M :(form)list)))
                           ((((SUBSENTENCE) :form->form->bool)
                             (q :form)) (p :form)))))))
                      (M :(form)list))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(form)list->((form)list->bool)->bool)
                   (z :(form)list))
                  ((GSPEC :((form)list->bool)->(form)list->bool)
                   (\(v :(form)list).
                    (((?) :((form)list->bool)->bool)
                     (\(M :(form)list).
                      ((((SETSPEC :(form)list->bool->(form)list->bool)
                         (v :(form)list))
                        ((((/\) :bool->bool->bool)
                          (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                            (p :form)) (M :(form)list)))
                         (((!) :(form->bool)->bool)
                          (\(q :form).
                           ((((==>) :bool->bool->bool)
                             (((MEM :form->(form)list->bool) (q :form))
                              (M :(form)list)))
                            ((((SUBSENTENCE) :form->form->bool)
                              (q :form)) (p :form)))))))
                       (M :(form)list))))))))
                ((((/\) :bool->bool->bool)
                  ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                     (p :form)) (x :(form)list)) (y :(form)list)))
                 ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                    (p :form)) (y :(form)list)) (z :(form)list)))))))
            ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
               (p :form)) (x :(form)list)) (z :(form)list)))))))))))) [56]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,6,55;
  ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :((form)list->bool)->((form)list->bool)->bool)
       ((GSPEC :((form)list->bool)->(form)list->bool)
        (\(v :(form)list).
         (((?) :((form)list->bool)->bool)
          (\(M :(form)list).
           ((((SETSPEC :(form)list->bool->(form)list->bool)
              (v :(form)list))
             ((((/\) :bool->bool->bool)
               (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                 (p :form)) (M :(form)list)))
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((==>) :bool->bool->bool)
                  (((MEM :form->(form)list->bool) (q :form))
                   (M :(form)list)))
                 ((((SUBSENTENCE) :form->form->bool) (q :form))
                  (p :form))))))) (M :(form)list)))))))
      (EMPTY :(form)list->bool))))
   ((((/\) :bool->bool->bool)
     (((!) :((form)list->bool)->bool)
      (\(x :(form)list).
       (((!) :((form)list->bool)->bool)
        (\(y :(form)list).
         ((((==>) :bool->bool->bool)
           ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form)) (x :(form)list)) (y :(form)list)))
          ((((/\) :bool->bool->bool)
            ((((IN) :(form)list->((form)list->bool)->bool)
              (x :(form)list))
             ((GSPEC :((form)list->bool)->(form)list->bool)
              (\(v :(form)list).
               (((?) :((form)list->bool)->bool)
                (\(M :(form)list).
                 ((((SETSPEC :(form)list->bool->(form)list->bool)
                    (v :(form)list))
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (M :(form)list)))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((==>) :bool->bool->bool)
                        (((MEM :form->(form)list->bool) (q :form))
                         (M :(form)list)))
                       ((((SUBSENTENCE) :form->form->bool) (q :form))
                        (p :form))))))) (M :(form)list))))))))
           ((((IN) :(form)list->((form)list->bool)->bool)
             (y :(form)list))
            ((GSPEC :((form)list->bool)->(form)list->bool)
             (\(v :(form)list).
              (((?) :((form)list->bool)->bool)
               (\(M :(form)list).
                ((((SETSPEC :(form)list->bool->(form)list->bool)
                   (v :(form)list))
                  ((((/\) :bool->bool->bool)
                    (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                      (p :form)) (M :(form)list)))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((==>) :bool->bool->bool)
                       (((MEM :form->(form)list->bool) (q :form))
                        (M :(form)list)))
                      ((((SUBSENTENCE) :form->form->bool) (q :form))
                       (p :form))))))) (M :(form)list))))))))))))))
    ((((/\) :bool->bool->bool)
      ((FINITE :((form)list->bool)->bool)
       ((GSPEC :((form)list->bool)->(form)list->bool)
        (\(v :(form)list).
         (((?) :((form)list->bool)->bool)
          (\(M :(form)list).
           ((((SETSPEC :(form)list->bool->(form)list->bool)
              (v :(form)list))
             ((((/\) :bool->bool->bool)
               (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                 (p :form)) (M :(form)list)))
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((==>) :bool->bool->bool)
                  (((MEM :form->(form)list->bool) (q :form))
                   (M :(form)list)))
                 ((((SUBSENTENCE) :form->form->bool) (q :form))
                  (p :form))))))) (M :(form)list))))))))
     ((((/\) :bool->bool->bool)
       (((!) :((form)list->bool)->bool)
        (\(x :(form)list).
         ((((==>) :bool->bool->bool)
           ((((IN) :(form)list->((form)list->bool)->bool)
             (x :(form)list))
            ((GSPEC :((form)list->bool)->(form)list->bool)
             (\(v :(form)list).
              (((?) :((form)list->bool)->bool)
               (\(M :(form)list).
                ((((SETSPEC :(form)list->bool->(form)list->bool)
                   (v :(form)list))
                  ((((/\) :bool->bool->bool)
                    (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                      (p :form)) (M :(form)list)))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((==>) :bool->bool->bool)
                       (((MEM :form->(form)list->bool) (q :form))
                        (M :(form)list)))
                      ((((SUBSENTENCE) :form->form->bool) (q :form))
                       (p :form))))))) (M :(form)list))))))))
          (((~) :bool->bool)
           ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form)) (x :(form)list)) (x :(form)list)))))))
      (((!) :((form)list->bool)->bool)
       (\(x :(form)list).
        (((!) :((form)list->bool)->bool)
         (\(y :(form)list).
          (((!) :((form)list->bool)->bool)
           (\(z :(form)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :(form)list->((form)list->bool)->bool)
                  (x :(form)list))
                 ((GSPEC :((form)list->bool)->(form)list->bool)
                  (\(v :(form)list).
                   (((?) :((form)list->bool)->bool)
                    (\(M :(form)list).
                     ((((SETSPEC :(form)list->bool->(form)list->bool)
                        (v :(form)list))
                       ((((/\) :bool->bool->bool)
                         (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                           (p :form)) (M :(form)list)))
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((((==>) :bool->bool->bool)
                            (((MEM :form->(form)list->bool) (q :form))
                             (M :(form)list)))
                           ((((SUBSENTENCE) :form->form->bool)
                             (q :form)) (p :form)))))))
                      (M :(form)list))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(form)list->((form)list->bool)->bool)
                   (y :(form)list))
                  ((GSPEC :((form)list->bool)->(form)list->bool)
                   (\(v :(form)list).
                    (((?) :((form)list->bool)->bool)
                     (\(M :(form)list).
                      ((((SETSPEC :(form)list->bool->(form)list->bool)
                         (v :(form)list))
                        ((((/\) :bool->bool->bool)
                          (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                            (p :form)) (M :(form)list)))
                         (((!) :(form->bool)->bool)
                          (\(q :form).
                           ((((==>) :bool->bool->bool)
                             (((MEM :form->(form)list->bool) (q :form))
                              (M :(form)list)))
                            ((((SUBSENTENCE) :form->form->bool)
                              (q :form)) (p :form)))))))
                       (M :(form)list))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(form)list->((form)list->bool)->bool)
                    (z :(form)list))
                   ((GSPEC :((form)list->bool)->(form)list->bool)
                    (\(v :(form)list).
                     (((?) :((form)list->bool)->bool)
                      (\(M :(form)list).
                       ((((SETSPEC :(form)list->bool->(form)list->bool)
                          (v :(form)list))
                         ((((/\) :bool->bool->bool)
                           (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                             (p :form)) (M :(form)list)))
                          (((!) :(form->bool)->bool)
                           (\(q :form).
                            ((((==>) :bool->bool->bool)
                              (((MEM :form->(form)list->bool)
                                (q :form)) (M :(form)list)))
                             ((((SUBSENTENCE) :form->form->bool)
                               (q :form)) (p :form)))))))
                        (M :(form)list))))))))
                 ((((/\) :bool->bool->bool)
                   ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                      (p :form)) (x :(form)list)) (y :(form)list)))
                  ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                     (p :form)) (y :(form)list)) (z :(form)list)))))))
             ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                (p :form)) (x :(form)list)) (z :(form)list))))))))))))) [57]
    by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),2,4,56;
qed by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [ITF]),2,57;
|miz}));;

let ACCESSIBILITY_LEMMA =
  (Miz3_inline.theorem "@binding:GL/completeness.ml:630:4:ACCESSIBILITY_LEMMA:0" {miz|!(p:form) (M:(form)list) (w:(form)list) 
    (q:form).
    ~(|-- :form->bool) (p:form) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (M:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (M:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (w:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (w:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
    Box (q:form) SUBFORMULA (p:form) /\
    (!(x:(form)list).
         (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
         (w:(form)list)
         (x:(form)list)
         ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list))
    ==> (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list) [1]
proof
  !(M:(form)list) (w:(form)list) (p:form) 
      (q:form).
      ~(|-- :form->bool) (p:form) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (M:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
      Box (q:form) SUBFORMULA (p:form) /\
      (!(x:(form)list).
           (GL_STANDARD_REL:form->(form)list->(form)list->bool)
           (p:form)
           (w:(form)list)
           (x:(form)list)
           ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list))
      ==> (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list) [2]
  proof
    let M w be (form)list;
    let p q be form;
    (!(x:(form)list).
         (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
         (w:(form)list)
         (x:(form)list)
         ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list))
    ==> Box (q:form) SUBFORMULA (p:form)
    ==> (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list)
    ==> (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (w:(form)list)
             ==> (q:form) SUBSENTENCE (p:form))
    ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (w:(form)list)
    ==> (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (M:(form)list)
             ==> (q:form) SUBSENTENCE (p:form))
    ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (M:(form)list)
    ==> ~(|-- :form->bool) (p:form)
    ==> (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list) [3]
    proof
      assume !(x:(form)list).
                 (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                 (p:form)
                 (w:(form)list)
                 (x:(form)list)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (x:(form)list) [4];
      assume Box (q:form) SUBFORMULA (p:form) [5];
      assume (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [6];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (w:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [7];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (w:(form)list) [8];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [9];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (M:(form)list) [10];
      assume ~(|-- :form->bool) (p:form) [11];
      ~(MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list)
      ==> (F:bool) [12]
      proof
        assume ~(MEM:form->(form)list->bool) (Box (q:form))
                (w:(form)list) [13];
        ((((==>) :bool->bool->bool)
          ((|-- :form->bool)
           (((Not) :form->form)
            ((CONJLIST :(form)list->form)
             (((CONS :form->(form)list->(form)list)
               (((Not) :form->form) (q :form)))
              (((CONS :form->(form)list->(form)list)
                (((Box) :form->form) (q :form)))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list))))))))
         (((MEM :form->(form)list->bool)
           (((Box) :form->form) (q :form))) (w :(form)list))) [14]
        proof
          assume ((|-- :form->bool)
                  (((Not) :form->form)
                   ((CONJLIST :(form)list->form)
                    (((CONS :form->(form)list->(form)list)
                      (((Not) :form->form) (q :form)))
                     (((CONS :form->(form)list->(form)list)
                       (((Box) :form->form) (q :form)))
                      (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                        (\(x :form).
                         (((_MATCH :form->(form->(form)list->bool)->(form)list)
                           (x :form))
                          (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(c :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool)
                                    (((Box) :form->form) (c :form)))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (((CONS :form->(form)list->(form)list)
                                     (c :form))
                                    (((CONS :form->(form)list->(form)list)
                                      (((Box) :form->form) (c :form)))
                                     (NIL :(form)list))))
                                  (v' :(form)list))))))))
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(_ :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool) (_ :form))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (NIL :(form)list)) (v' :(form)list)))))))))))
                       (w :(form)list))))))) [15];
          (((!) :(form->bool)->bool)
           (\(q' :form).
            ((((==>) :bool->bool->bool)
              (((MEM :form->(form)list->bool) (q' :form))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (((Box) :form->form) (c :form)))
                             (NIL :(form)list))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list))))
             (((MEM :form->(form)list->bool) (q' :form))
              (w :(form)list))))) [16]
          proof
            let q' be form;
            (?(q:form).
                 (q':form) = Box (q:form) /\
                 (MEM:form->(form)list->bool) (q':form) (w:(form)list))
            ==> (MEM:form->(form)list->bool) (q':form) (w:(form)list) [17]
              by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] (MESON_TAC []),11,10,9,8,7,6,5,15;
          qed
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (exec_tactic "let MEM_FLATMAP_LEMMA =\n  prove\n    ((parse_term\n        \"!p l. MEM p (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) l) <=>\\n           (?q. p = Box q /\\\\ MEM p l)\"),\n      (then_\n         (thenl_\n            (then_\n               (thenl_\n                  (then_\n                     (then_\n                        (then_ (then_ GEN_TAC LIST_INDUCT_TAC)\n                           (REWRITE_TAC [MEM; FLATMAP]))\n                        (REWRITE_TAC [MEM_APPEND]))\n                     (ASM_CASES_TAC (parse_term \"?c. h = Box c\")))\n                  [then_\n                     (then_ (POP_ASSUM (CHOOSE_THEN SUBST_VAR_TAC))\n                        (ASM_REWRITE_TAC [MEM])) (MESON_TAC []);\n                  ALL_TAC])\n               (SUBGOAL_THEN\n                  (parse_term\n                     \"~ MEM p (match h with Box c -> [Box c] | _ -> [])\")\n                  (fun th -> ASM_REWRITE_TAC [th])))\n            [then_\n               (then_\n                  (then_ (POP_ASSUM MP_TAC)\n                     (STRUCT_CASES_TAC\n                        (SPEC (parse_term \"h:form\") (cases \"form\"))))\n                  (REWRITE_TAC [MEM; distinctness \"form\"; injectivity \"form\"]))\n               (MESON_TAC []);\n            ALL_TAC]) (POP_ASSUM (fun th -> MESON_TAC [th]))))\nand CONJLIST_FLATMAP_DOT_BOX_LEMMA =\n  prove\n    ((parse_term\n        \"!w. |-- (CONJLIST (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) w)\\n              -->\\n              CONJLIST (MAP (Box)\\n                (FLATMAP (\\\\x. match x with Box c -> [c; Box c] | _ -> []) w)))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (then_\n                                          (thenl_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (thenl_\n                                                         (then_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (thenl_\n                                                                    LIST_INDUCT_TAC\n                                                                    [\n                                                                    REWRITE_TAC\n                                                                    [FLATMAP;\n                                                                    MAP;\n                                                                    GL_imp_refl_th];\n                                                                    ALL_TAC])\n                                                                    (REWRITE_TAC\n                                                                    [FLATMAP;\n                                                                    MAP_APPEND]))\n                                                                  (MATCH_MP_TAC\n                                                                    GL_imp_trans))\n                                                               (EXISTS_TAC\n                                                                  (parse_term\n                                                                    \"CONJLIST (match h with Box c -> [Box c] | _ -> []) &&\\n       CONJLIST (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) t)\")))\n                                                            CONJ_TAC)\n                                                         [then_\n                                                            (MATCH_MP_TAC\n                                                               GL_iff_imp1)\n                                                            (MATCH_ACCEPT_TAC\n                                                               CONJLIST_APPEND);\n                                                         ALL_TAC])\n                                                      (MATCH_MP_TAC\n                                                         GL_imp_trans))\n                                                   (EXISTS_TAC\n                                                      (parse_term\n                                                         \"CONJLIST (MAP (Box) (match h with Box c -> [c; Box c] | _ -> [])) &&\\n       CONJLIST (MAP (Box)\\n         (FLATMAP (\\\\x. match x with Box c -> [c; Box c] | _ -> []) t))\")))\n                                                CONJ_TAC)\n                                             [ALL_TAC;\n                                             then_ (MATCH_MP_TAC GL_iff_imp2)\n                                               (MATCH_ACCEPT_TAC\n                                                  CONJLIST_APPEND)])\n                                          (MATCH_MP_TAC GL_and_intro))\n                                       CONJ_TAC)\n                                    [ALL_TAC;\n                                    ASM_MESON_TAC\n                                      [GL_imp_trans; GL_and_right_th]])\n                                 (MATCH_MP_TAC GL_imp_trans))\n                              (EXISTS_TAC\n                                 (parse_term\n                                    \"CONJLIST (match h with Box c -> [Box c] | _ -> [])\")))\n                           CONJ_TAC)\n                        [MATCH_ACCEPT_TAC GL_and_left_th; ALL_TAC])\n                     (POP_ASSUM (K ALL_TAC)))\n                  (STRUCT_CASES_TAC\n                     (SPEC (parse_term \"h:form\") (cases \"form\"))))\n               (REWRITE_TAC [distinctness \"form\"; MAP; GL_imp_refl_th]))\n            (REWRITE_TAC [CONJLIST; NOT_CONS_NIL]))\n         (MATCH_ACCEPT_TAC GL_dot_box))) in\nREWRITE_TAC [MEM_FLATMAP_LEMMA]"),11,10,9,8,7,6,5,15,17;
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((==>) :bool->bool->bool)
              (((MEM :form->(form)list->bool) (q :form))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (((Box) :form->form) (c :form)))
                             (NIL :(form)list))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list))))
             (((MEM :form->(form)list->bool) (q :form))
              (w :(form)list))))) [18]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (GEN_TAC),11,10,9,8,7,6,5,15,16;
          ((|-- :form->bool)
           ((((-->) :form->form->form)
             ((CONJLIST :(form)list->form)
              (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                (\(x :form).
                 (((_MATCH :form->(form->(form)list->bool)->(form)list)
                   (x :form))
                  (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(c :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool)
                            (((Box) :form->form) (c :form))) (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (c :form)))
                            (NIL :(form)list))) (v' :(form)list))))))))
                   (\(v :form).
                    (\(v' :(form)list).
                     (((?) :(form->bool)->bool)
                      (\(_ :form).
                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                         (((GEQ :form->form->bool) (_ :form))
                          (v :form)))
                        (((GEQ :(form)list->(form)list->bool)
                          (NIL :(form)list)) (v' :(form)list)))))))))))
               (w :(form)list))))
            ((CONJLIST :(form)list->form)
             (((MAP :(form->form)->(form)list->(form)list)
               ((Box) :form->form))
              (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                (\(x :form).
                 (((_MATCH :form->(form->(form)list->bool)->(form)list)
                   (x :form))
                  (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(c :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool)
                            (((Box) :form->form) (c :form))) (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (((CONS :form->(form)list->(form)list)
                             (c :form))
                            (((CONS :form->(form)list->(form)list)
                              (((Box) :form->form) (c :form)))
                             (NIL :(form)list)))) (v' :(form)list))))))))
                   (\(v :form).
                    (\(v' :(form)list).
                     (((?) :(form->bool)->bool)
                      (\(_ :form).
                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                         (((GEQ :form->form->bool) (_ :form))
                          (v :form)))
                        (((GEQ :(form)list->(form)list->bool)
                          (NIL :(form)list)) (v' :(form)list)))))))))))
               (w :(form)list)))))) [19]
            by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] (exec_tactic "let MEM_FLATMAP_LEMMA =\n  prove\n    ((parse_term\n        \"!p l. MEM p (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) l) <=>\\n           (?q. p = Box q /\\\\ MEM p l)\"),\n      (then_\n         (thenl_\n            (then_\n               (thenl_\n                  (then_\n                     (then_\n                        (then_ (then_ GEN_TAC LIST_INDUCT_TAC)\n                           (REWRITE_TAC [MEM; FLATMAP]))\n                        (REWRITE_TAC [MEM_APPEND]))\n                     (ASM_CASES_TAC (parse_term \"?c. h = Box c\")))\n                  [then_\n                     (then_ (POP_ASSUM (CHOOSE_THEN SUBST_VAR_TAC))\n                        (ASM_REWRITE_TAC [MEM])) (MESON_TAC []);\n                  ALL_TAC])\n               (SUBGOAL_THEN\n                  (parse_term\n                     \"~ MEM p (match h with Box c -> [Box c] | _ -> [])\")\n                  (fun th -> ASM_REWRITE_TAC [th])))\n            [then_\n               (then_\n                  (then_ (POP_ASSUM MP_TAC)\n                     (STRUCT_CASES_TAC\n                        (SPEC (parse_term \"h:form\") (cases \"form\"))))\n                  (REWRITE_TAC [MEM; distinctness \"form\"; injectivity \"form\"]))\n               (MESON_TAC []);\n            ALL_TAC]) (POP_ASSUM (fun th -> MESON_TAC [th]))))\nand CONJLIST_FLATMAP_DOT_BOX_LEMMA =\n  prove\n    ((parse_term\n        \"!w. |-- (CONJLIST (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) w)\\n              -->\\n              CONJLIST (MAP (Box)\\n                (FLATMAP (\\\\x. match x with Box c -> [c; Box c] | _ -> []) w)))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (then_\n                                          (thenl_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (thenl_\n                                                         (then_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (thenl_\n                                                                    LIST_INDUCT_TAC\n                                                                    [\n                                                                    REWRITE_TAC\n                                                                    [FLATMAP;\n                                                                    MAP;\n                                                                    GL_imp_refl_th];\n                                                                    ALL_TAC])\n                                                                    (REWRITE_TAC\n                                                                    [FLATMAP;\n                                                                    MAP_APPEND]))\n                                                                  (MATCH_MP_TAC\n                                                                    GL_imp_trans))\n                                                               (EXISTS_TAC\n                                                                  (parse_term\n                                                                    \"CONJLIST (match h with Box c -> [Box c] | _ -> []) &&\\n       CONJLIST (FLATMAP (\\\\x. match x with Box c -> [Box c] | _ -> []) t)\")))\n                                                            CONJ_TAC)\n                                                         [then_\n                                                            (MATCH_MP_TAC\n                                                               GL_iff_imp1)\n                                                            (MATCH_ACCEPT_TAC\n                                                               CONJLIST_APPEND);\n                                                         ALL_TAC])\n                                                      (MATCH_MP_TAC\n                                                         GL_imp_trans))\n                                                   (EXISTS_TAC\n                                                      (parse_term\n                                                         \"CONJLIST (MAP (Box) (match h with Box c -> [c; Box c] | _ -> [])) &&\\n       CONJLIST (MAP (Box)\\n         (FLATMAP (\\\\x. match x with Box c -> [c; Box c] | _ -> []) t))\")))\n                                                CONJ_TAC)\n                                             [ALL_TAC;\n                                             then_ (MATCH_MP_TAC GL_iff_imp2)\n                                               (MATCH_ACCEPT_TAC\n                                                  CONJLIST_APPEND)])\n                                          (MATCH_MP_TAC GL_and_intro))\n                                       CONJ_TAC)\n                                    [ALL_TAC;\n                                    ASM_MESON_TAC\n                                      [GL_imp_trans; GL_and_right_th]])\n                                 (MATCH_MP_TAC GL_imp_trans))\n                              (EXISTS_TAC\n                                 (parse_term\n                                    \"CONJLIST (match h with Box c -> [Box c] | _ -> [])\")))\n                           CONJ_TAC)\n                        [MATCH_ACCEPT_TAC GL_and_left_th; ALL_TAC])\n                     (POP_ASSUM (K ALL_TAC)))\n                  (STRUCT_CASES_TAC\n                     (SPEC (parse_term \"h:form\") (cases \"form\"))))\n               (REWRITE_TAC [distinctness \"form\"; MAP; GL_imp_refl_th]))\n            (REWRITE_TAC [CONJLIST; NOT_CONS_NIL]))\n         (MATCH_ACCEPT_TAC GL_dot_box))) in\nREWRITE_TAC [CONJLIST_FLATMAP_DOT_BOX_LEMMA]"),11,10,9,8,7,6,5,15;
          !(l:(form)list) (x:form) (y:form).
              (|-- :form->bool)
              (Not (Not (y:form) &&
                    (CONJLIST:(form)list->form)
                    ((CONS:form->(form)list->(form)list) (x:form)
                    (l:(form)list))))
              ==> (|-- :form->bool)
                  ((CONJLIST:(form)list->form)
                   ((MAP:(form->form)->(form)list->(form)list)
                    ((Box):form->form)
                   (l:(form)list)) -->
                   Box ((x:form) --> (y:form))) [20]
          proof
            let l be (form)list;
            let x y be form;
            assume (|-- :form->bool)
                   (Not (Not (y:form) &&
                         (CONJLIST:(form)list->form)
                         ((CONS:form->(form)list->(form)list) (x:form)
                         (l:(form)list)))) [21];
            (|-- :form->bool)
            ((CONJLIST:(form)list->form)
             ((MAP:(form->form)->(form)list->(form)list)
              ((Box):form->form)
             (l:(form)list)) -->
             Box (CONJLIST:(form)list->form) (l:(form)list)) [22]
              by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] (MESON_TAC [CONJLIST_MAP_BOX; GL_iff_imp1]),11,10,9,8,7,6,5,15,21;
            (|-- :form->bool)
            (Not (y:form) -->
             (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (x:form)
             (l:(form)list)) -->
             (False:form)) [23]
              by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] (ASM_MESON_TAC [GL_shunt; GL_not_def]),11,10,9,8,7,6,5,15,21;
            (|-- :form->bool)
            (((CONJLIST:(form)list->form)
              ((CONS:form->(form)list->(form)list) (x:form)
              (l:(form)list)) -->
              (False:form)) -->
             Not (CONJLIST:(form)list->form)
                 ((CONS:form->(form)list->(form)list) (x:form)
                 (l:(form)list))) [24]
              by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] (MESON_TAC [GL_axiom_not; GL_iff_imp2]),11,10,9,8,7,6,5,15,21;
            (|-- :form->bool)
            (Not (CONJLIST:(form)list->form)
                 ((CONS:form->(form)list->(form)list) (x:form)
                 (l:(form)list)) -->
             Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                  (x:form))) [25] by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] (MESON_TAC
  [GL_contrapos_eq;
  CONJLIST_CONS;
  GL_and_comm_th;
  GL_iff_imp2;
  GL_iff_imp1;
  GL_imp_trans]),11,10,9,8,7,6,5,15,21;
            (|-- :form->bool)
            (((CONJLIST:(form)list->form)
              ((CONS:form->(form)list->(form)list) (x:form)
              (l:(form)list)) -->
              (False:form)) -->
             Not (CONJLIST:(form)list->form)
                 ((CONS:form->(form)list->(form)list) (x:form)
                 (l:(form)list))) /\
            (|-- :form->bool)
            (Not (CONJLIST:(form)list->form)
                 ((CONS:form->(form)list->(form)list) (x:form)
                 (l:(form)list)) -->
             Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                  (x:form))) [26]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 2 (CONJ_TAC),11,10,9,8,7,6,5,15,21,24,25;
            ?(q:form).
                (|-- :form->bool)
                (((CONJLIST:(form)list->form)
                  ((CONS:form->(form)list->(form)list) (x:form)
                  (l:(form)list)) -->
                  (False:form)) -->
                 (q:form)) /\
                (|-- :form->bool)
                ((q:form) -->
                 Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                      (x:form))) [27]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (EXISTS_TAC (parse_term "Not (CONJLIST(CONS x l))")),11,10,9,8,7,6,5,15,21,26;
            (|-- :form->bool)
            (((CONJLIST:(form)list->form)
              ((CONS:form->(form)list->(form)list) (x:form)
              (l:(form)list)) -->
              (False:form)) -->
             Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                  (x:form))) [28]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (MATCH_MP_TAC GL_imp_trans),11,10,9,8,7,6,5,15,21,27;
            (|-- :form->bool)
            (Not (y:form) -->
             (CONJLIST:(form)list->form)
             ((CONS:form->(form)list->(form)list) (x:form)
             (l:(form)list)) -->
             (False:form)) /\
            (|-- :form->bool)
            (((CONJLIST:(form)list->form)
              ((CONS:form->(form)list->(form)list) (x:form)
              (l:(form)list)) -->
              (False:form)) -->
             Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                  (x:form))) [29]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 2 (CONJ_TAC),11,10,9,8,7,6,5,15,21,23,28;
            ?(q:form).
                (|-- :form->bool) (Not (y:form) --> (q:form)) /\
                (|-- :form->bool)
                ((q:form) -->
                 Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                      (x:form))) [30]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (EXISTS_TAC (parse_term "CONJLIST (CONS x l) --> False")),11,10,9,8,7,6,5,15,21,29;
            (|-- :form->bool)
            (Not (y:form) -->
             Not ((CONJLIST:(form)list->form) (l:(form)list) &&
                  (x:form))) [31]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (MATCH_MP_TAC GL_imp_trans),11,10,9,8,7,6,5,15,21,30;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (l:(form)list) && (x:form) -->
             (y:form)) [32]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (ONCE_REWRITE_TAC [GSYM GL_contrapos_eq]),11,10,9,8,7,6,5,15,21,31;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form) (l:(form)list) -->
             (x:form) -->
             (y:form)) [33]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (MATCH_MP_TAC GL_shunt),11,10,9,8,7,6,5,15,21,32;
            (|-- :form->bool)
            (Box (CONJLIST:(form)list->form) (l:(form)list) -->
             Box ((x:form) --> (y:form))) [34]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (MATCH_MP_TAC GL_imp_box),11,10,9,8,7,6,5,15,21,33;
            (|-- :form->bool)
            ((CONJLIST:(form)list->form)
             ((MAP:(form->form)->(form)list->(form)list)
              ((Box):form->form)
             (l:(form)list)) -->
             Box (CONJLIST:(form)list->form) (l:(form)list)) /\
            (|-- :form->bool)
            (Box (CONJLIST:(form)list->form) (l:(form)list) -->
             Box ((x:form) --> (y:form))) [35]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 2 (CONJ_TAC),11,10,9,8,7,6,5,15,21,22,34;
            ?(q:form).
                (|-- :form->bool)
                ((CONJLIST:(form)list->form)
                 ((MAP:(form->form)->(form)list->(form)list)
                  ((Box):form->form)
                 (l:(form)list)) -->
                 (q:form)) /\
                (|-- :form->bool)
                ((q:form) --> Box ((x:form) --> (y:form))) [36]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (EXISTS_TAC (parse_term "Box (CONJLIST l)")),11,10,9,8,7,6,5,15,21,35;
          qed
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; ""] 1 (MATCH_MP_TAC GL_imp_trans),11,10,9,8,7,6,5,15,21,36;
          !(x:form) (y:form) (l:(form)list).
              (|-- :form->bool)
              (Not (Not (y:form) &&
                    (CONJLIST:(form)list->form)
                    ((CONS:form->(form)list->(form)list) (x:form)
                    (l:(form)list))))
              ==> (|-- :form->bool)
                  ((CONJLIST:(form)list->form)
                   ((MAP:(form->form)->(form)list->(form)list)
                    ((Box):form->form)
                   (l:(form)list)) -->
                   Box ((x:form) --> (y:form))) [37]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (REPEAT STRIP_TAC),11,10,9,8,7,6,5,15,20;
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(x :form).
              (((!) :(form->bool)->bool)
               (\(y :form).
                (((!) :((form)list->bool)->bool)
                 (\(l :(form)list).
                  ((((==>) :bool->bool->bool)
                    ((|-- :form->bool)
                     (((Not) :form->form)
                      ((((&&) :form->form->form)
                        (((Not) :form->form) (y :form)))
                       ((CONJLIST :(form)list->form)
                        (((CONS :form->(form)list->(form)list)
                          (x :form)) (l :(form)list)))))))
                   ((|-- :form->bool)
                    ((((-->) :form->form->form)
                      ((CONJLIST :(form)list->form)
                       (((MAP :(form->form)->(form)list->(form)list)
                         ((Box) :form->form)) (l :(form)list))))
                     (((Box) :form->form)
                      ((((-->) :form->form->form) (x :form)) (y :form)))))))))))))
           ((|-- :form->bool)
            ((((-->) :form->form->form)
              ((CONJLIST :(form)list->form)
               (((MAP :(form->form)->(form)list->(form)list)
                 ((Box) :form->form))
                (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                  (\(x :form).
                   (((_MATCH :form->(form->(form)list->bool)->(form)list)
                     (x :form))
                    (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(c :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool)
                              (((Box) :form->form) (c :form)))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (((CONS :form->(form)list->(form)list)
                               (c :form))
                              (((CONS :form->(form)list->(form)list)
                                (((Box) :form->form) (c :form)))
                               (NIL :(form)list)))) (v' :(form)list))))))))
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(_ :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool) (_ :form))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (NIL :(form)list)) (v' :(form)list)))))))))))
                 (w :(form)list)))))
             (((Box) :form->form)
              ((((-->) :form->form->form)
                (((Box) :form->form) (q :form))) (q :form)))))) [38]
          proof
            assume !(x:form) (y:form) (l:(form)list).
                       (|-- :form->bool)
                       (Not (Not (y:form) &&
                             (CONJLIST:(form)list->form)
                             ((CONS:form->(form)list->(form)list)
                              (x:form)
                             (l:(form)list))))
                       ==> (|-- :form->bool)
                           ((CONJLIST:(form)list->form)
                            ((MAP:(form->form)->(form)list->(form)list)
                             ((Box):form->form)
                            (l:(form)list)) -->
                            Box ((x:form) --> (y:form))) [39];
            ((((==>) :bool->bool->bool)
              ((|-- :form->bool)
               (((Not) :form->form)
                ((((COND :bool->form->form->form)
                   ((((=) :(form)list->(form)list->bool)
                     (((CONS :form->(form)list->(form)list)
                       (((Box) :form->form) (q :form)))
                      (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                        (\(x :form).
                         (((_MATCH :form->(form->(form)list->bool)->(form)list)
                           (x :form))
                          (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(c :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool)
                                    (((Box) :form->form) (c :form)))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (((CONS :form->(form)list->(form)list)
                                     (c :form))
                                    (((CONS :form->(form)list->(form)list)
                                      (((Box) :form->form) (c :form)))
                                     (NIL :(form)list))))
                                  (v' :(form)list))))))))
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(_ :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool) (_ :form))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (NIL :(form)list)) (v' :(form)list)))))))))))
                       (w :(form)list)))) (NIL :(form)list)))
                  (((Not) :form->form) (q :form)))
                 ((((&&) :form->form->form)
                   (((Not) :form->form) (q :form)))
                  ((CONJLIST :(form)list->form)
                   (((CONS :form->(form)list->(form)list)
                     (((Box) :form->form) (q :form)))
                    (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                      (\(x :form).
                       (((_MATCH :form->(form->(form)list->bool)->(form)list)
                         (x :form))
                        (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(c :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool)
                                  (((Box) :form->form) (c :form)))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (((CONS :form->(form)list->(form)list)
                                   (c :form))
                                  (((CONS :form->(form)list->(form)list)
                                    (((Box) :form->form) (c :form)))
                                   (NIL :(form)list))))
                                (v' :(form)list))))))))
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(_ :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool) (_ :form))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (NIL :(form)list)) (v' :(form)list)))))))))))
                     (w :(form)list)))))))))
             ((|-- :form->bool)
              (((Not) :form->form)
               ((((&&) :form->form->form)
                 (((Not) :form->form) (q :form)))
                ((CONJLIST :(form)list->form)
                 (((CONS :form->(form)list->(form)list)
                   (((Box) :form->form) (q :form)))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (c :form))
                                (((CONS :form->(form)list->(form)list)
                                  (((Box) :form->form) (c :form)))
                                 (NIL :(form)list)))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list)))))))) [40]
            proof
              assume ((|-- :form->bool)
                      (((Not) :form->form)
                       ((((COND :bool->form->form->form)
                          ((((=) :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (((Box) :form->form) (q :form)))
                             (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                               (\(x :form).
                                (((_MATCH :form->(form->(form)list->bool)->(form)list)
                                  (x :form))
                                 (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                                   (\(v :form).
                                    (\(v' :(form)list).
                                     (((?) :(form->bool)->bool)
                                      (\(c :form).
                                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                                         (((GEQ :form->form->bool)
                                           (((Box) :form->form)
                                            (c :form))) (v :form)))
                                        (((GEQ :(form)list->(form)list->bool)
                                          (((CONS :form->(form)list->(form)list)
                                            (c :form))
                                           (((CONS :form->(form)list->(form)list)
                                             (((Box) :form->form)
                                              (c :form)))
                                            (NIL :(form)list))))
                                         (v' :(form)list))))))))
                                  (\(v :form).
                                   (\(v' :(form)list).
                                    (((?) :(form->bool)->bool)
                                     (\(_ :form).
                                      (((_UNGUARDED_PATTERN :bool->bool->bool)
                                        (((GEQ :form->form->bool)
                                          (_ :form)) (v :form)))
                                       (((GEQ :(form)list->(form)list->bool)
                                         (NIL :(form)list))
                                        (v' :(form)list)))))))))))
                              (w :(form)list)))) (NIL :(form)list)))
                         (((Not) :form->form) (q :form)))
                        ((((&&) :form->form->form)
                          (((Not) :form->form) (q :form)))
                         ((CONJLIST :(form)list->form)
                          (((CONS :form->(form)list->(form)list)
                            (((Box) :form->form) (q :form)))
                           (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                             (\(x :form).
                              (((_MATCH :form->(form->(form)list->bool)->(form)list)
                                (x :form))
                               (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                                 (\(v :form).
                                  (\(v' :(form)list).
                                   (((?) :(form->bool)->bool)
                                    (\(c :form).
                                     (((_UNGUARDED_PATTERN :bool->bool->bool)
                                       (((GEQ :form->form->bool)
                                         (((Box) :form->form)
                                          (c :form))) (v :form)))
                                      (((GEQ :(form)list->(form)list->bool)
                                        (((CONS :form->(form)list->(form)list)
                                          (c :form))
                                         (((CONS :form->(form)list->(form)list)
                                           (((Box) :form->form)
                                            (c :form)))
                                          (NIL :(form)list))))
                                       (v' :(form)list))))))))
                                (\(v :form).
                                 (\(v' :(form)list).
                                  (((?) :(form->bool)->bool)
                                   (\(_ :form).
                                    (((_UNGUARDED_PATTERN :bool->bool->bool)
                                      (((GEQ :form->form->bool)
                                        (_ :form)) (v :form)))
                                     (((GEQ :(form)list->(form)list->bool)
                                       (NIL :(form)list))
                                      (v' :(form)list)))))))))))
                            (w :(form)list)))))))) [41];
              ((((==>) :bool->bool->bool)
                ((|-- :form->bool)
                 (((Not) :form->form)
                  ((((&&) :form->form->form)
                    (((Not) :form->form) (q :form)))
                   ((CONJLIST :(form)list->form)
                    (((CONS :form->(form)list->(form)list)
                      (((Box) :form->form) (q :form)))
                     (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                       (\(x :form).
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          (x :form))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list)))))))))))
                      (w :(form)list))))))))
               ((|-- :form->bool)
                (((Not) :form->form)
                 ((((&&) :form->form->form)
                   (((Not) :form->form) (q :form)))
                  ((CONJLIST :(form)list->form)
                   (((CONS :form->(form)list->(form)list)
                     (((Box) :form->form) (q :form)))
                    (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                      (\(x :form).
                       (((_MATCH :form->(form->(form)list->bool)->(form)list)
                         (x :form))
                        (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(c :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool)
                                  (((Box) :form->form) (c :form)))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (((CONS :form->(form)list->(form)list)
                                   (c :form))
                                  (((CONS :form->(form)list->(form)list)
                                    (((Box) :form->form) (c :form)))
                                   (NIL :(form)list))))
                                (v' :(form)list))))))))
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(_ :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool) (_ :form))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (NIL :(form)list)) (v' :(form)list)))))))))))
                     (w :(form)list)))))))) [42]
              proof
                assume ((|-- :form->bool)
                        (((Not) :form->form)
                         ((((&&) :form->form->form)
                           (((Not) :form->form) (q :form)))
                          ((CONJLIST :(form)list->form)
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (q :form)))
                            (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                              (\(x :form).
                               (((_MATCH :form->(form->(form)list->bool)->(form)list)
                                 (x :form))
                                (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                                  (\(v :form).
                                   (\(v' :(form)list).
                                    (((?) :(form->bool)->bool)
                                     (\(c :form).
                                      (((_UNGUARDED_PATTERN :bool->bool->bool)
                                        (((GEQ :form->form->bool)
                                          (((Box) :form->form)
                                           (c :form))) (v :form)))
                                       (((GEQ :(form)list->(form)list->bool)
                                         (((CONS :form->(form)list->(form)list)
                                           (c :form))
                                          (((CONS :form->(form)list->(form)list)
                                            (((Box) :form->form)
                                             (c :form)))
                                           (NIL :(form)list))))
                                        (v' :(form)list))))))))
                                 (\(v :form).
                                  (\(v' :(form)list).
                                   (((?) :(form->bool)->bool)
                                    (\(_ :form).
                                     (((_UNGUARDED_PATTERN :bool->bool->bool)
                                       (((GEQ :form->form->bool)
                                         (_ :form)) (v :form)))
                                      (((GEQ :(form)list->(form)list->bool)
                                        (NIL :(form)list))
                                       (v' :(form)list)))))))))))
                             (w :(form)list))))))) [43];
              qed
                by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] (POP_ASSUM MATCH_ACCEPT_TAC),11,10,9,8,7,6,5,43;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (HYP_TAC "incons" (REWRITE_RULE [NOT_CONS_NIL])),11,10,9,8,7,6,5,41,42;
            ((|-- :form->bool)
             (((Not) :form->form)
              ((((&&) :form->form->form)
                (((Not) :form->form) (q :form)))
               ((CONJLIST :(form)list->form)
                (((CONS :form->(form)list->(form)list)
                  (((Box) :form->form) (q :form)))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))))))) [44]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (HYP_TAC "incons" (ONCE_REWRITE_RULE [CONJLIST])),11,10,9,8,7,6,5,15,40;
            ((|-- :form->bool)
             ((((-->) :form->form->form)
               ((CONJLIST :(form)list->form)
                (((MAP :(form->form)->(form)list->(form)list)
                  ((Box) :form->form))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list)))))
              (((Box) :form->form)
               ((((-->) :form->form->form)
                 (((Box) :form->form) (q :form))) (q :form))))) [45]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; "XIMP"] 1 (POP_ASSUM MATCH_MP_TAC),11,10,9,8,7,6,5,15,39,44;
          qed
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"; "XIMP"] 1 (ALL_TAC),11,10,9,8,7,6,5,15,39,45;
          ((|-- :form->bool)
           ((((-->) :form->form->form)
             ((CONJLIST :(form)list->form)
              (((MAP :(form->form)->(form)list->(form)list)
                ((Box) :form->form))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list)))))
            (((Box) :form->form)
             ((((-->) :form->form->form)
               (((Box) :form->form) (q :form))) (q :form))))) [46]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 2 (CLAIM_TAC "XIMP"
  (parse_term
     "!x y l.\n        |-- (Not (Not y && CONJLIST (CONS x l)))\n        ==> |-- ((CONJLIST (MAP (Box) l)) --> Box(x --> y))")),11,10,9,8,7,6,5,15,37,38;
          ((((/\) :bool->bool->bool)
            ((|-- :form->bool)
             ((((-->) :form->form->form)
               ((CONJLIST :(form)list->form)
                (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                  (\(x :form).
                   (((_MATCH :form->(form->(form)list->bool)->(form)list)
                     (x :form))
                    (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(c :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool)
                              (((Box) :form->form) (c :form)))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list))) (v' :(form)list))))))))
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(_ :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool) (_ :form))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (NIL :(form)list)) (v' :(form)list)))))))))))
                 (w :(form)list))))
              ((CONJLIST :(form)list->form)
               (((MAP :(form->form)->(form)list->(form)list)
                 ((Box) :form->form))
                (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                  (\(x :form).
                   (((_MATCH :form->(form->(form)list->bool)->(form)list)
                     (x :form))
                    (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(c :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool)
                              (((Box) :form->form) (c :form)))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (((CONS :form->(form)list->(form)list)
                               (c :form))
                              (((CONS :form->(form)list->(form)list)
                                (((Box) :form->form) (c :form)))
                               (NIL :(form)list)))) (v' :(form)list))))))))
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(_ :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool) (_ :form))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (NIL :(form)list)) (v' :(form)list)))))))))))
                 (w :(form)list)))))))
           ((|-- :form->bool)
            ((((-->) :form->form->form)
              ((CONJLIST :(form)list->form)
               (((MAP :(form->form)->(form)list->(form)list)
                 ((Box) :form->form))
                (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                  (\(x :form).
                   (((_MATCH :form->(form->(form)list->bool)->(form)list)
                     (x :form))
                    (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(c :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool)
                              (((Box) :form->form) (c :form)))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (((CONS :form->(form)list->(form)list)
                               (c :form))
                              (((CONS :form->(form)list->(form)list)
                                (((Box) :form->form) (c :form)))
                               (NIL :(form)list)))) (v' :(form)list))))))))
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(_ :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool) (_ :form))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (NIL :(form)list)) (v' :(form)list)))))))))))
                 (w :(form)list)))))
             (((Box) :form->form)
              ((((-->) :form->form->form)
                (((Box) :form->form) (q :form))) (q :form)))))) [47]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 2 (CONJ_TAC),11,10,9,8,7,6,5,15,19,46;
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((|-- :form->bool)
               ((((-->) :form->form->form)
                 ((CONJLIST :(form)list->form)
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list)))) (q' :form))))
             ((|-- :form->bool)
              ((((-->) :form->form->form) (q' :form))
               (((Box) :form->form)
                ((((-->) :form->form->form)
                  (((Box) :form->form) (q :form))) (q :form)))))))) [48]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (EXISTS_TAC
  (parse_term
     "CONJLIST (MAP (Box)\n        (FLATMAP (\\x. match x with Box c -> [c; Box c] | _ -> []) w))")),11,10,9,8,7,6,5,15,47;
          ((|-- :form->bool)
           ((((-->) :form->form->form)
             ((CONJLIST :(form)list->form)
              (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                (\(x :form).
                 (((_MATCH :form->(form->(form)list->bool)->(form)list)
                   (x :form))
                  (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(c :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool)
                            (((Box) :form->form) (c :form))) (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (c :form)))
                            (NIL :(form)list))) (v' :(form)list))))))))
                   (\(v :form).
                    (\(v' :(form)list).
                     (((?) :(form->bool)->bool)
                      (\(_ :form).
                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                         (((GEQ :form->form->bool) (_ :form))
                          (v :form)))
                        (((GEQ :(form)list->(form)list->bool)
                          (NIL :(form)list)) (v' :(form)list)))))))))))
               (w :(form)list))))
            (((Box) :form->form)
             ((((-->) :form->form->form)
               (((Box) :form->form) (q :form))) (q :form))))) [49]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (MATCH_MP_TAC GL_imp_trans),11,10,9,8,7,6,5,15,48;
          ((((/\) :bool->bool->bool)
            ((|-- :form->bool)
             ((((-->) :form->form->form)
               ((CONJLIST :(form)list->form)
                (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                  (\(x :form).
                   (((_MATCH :form->(form->(form)list->bool)->(form)list)
                     (x :form))
                    (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(c :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool)
                              (((Box) :form->form) (c :form)))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list))) (v' :(form)list))))))))
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(_ :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool) (_ :form))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (NIL :(form)list)) (v' :(form)list)))))))))))
                 (w :(form)list))))
              (((Box) :form->form)
               ((((-->) :form->form->form)
                 (((Box) :form->form) (q :form))) (q :form))))))
           ((|-- :form->bool)
            ((((-->) :form->form->form)
              (((Box) :form->form)
               ((((-->) :form->form->form)
                 (((Box) :form->form) (q :form))) (q :form))))
             (((Box) :form->form) (q :form))))) [50]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (REWRITE_TAC [GL_axiom_lob]),11,10,9,8,7,6,5,15,49;
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((|-- :form->bool)
               ((((-->) :form->form->form)
                 ((CONJLIST :(form)list->form)
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list)))) (q' :form))))
             ((|-- :form->bool)
              ((((-->) :form->form->form) (q' :form))
               (((Box) :form->form) (q :form))))))) [51]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (EXISTS_TAC (parse_term "Box(Box q --> q)")),11,10,9,8,7,6,5,15,50;
          ((|-- :form->bool)
           ((((-->) :form->form->form)
             ((CONJLIST :(form)list->form)
              (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                (\(x :form).
                 (((_MATCH :form->(form->(form)list->bool)->(form)list)
                   (x :form))
                  (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(c :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool)
                            (((Box) :form->form) (c :form))) (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (c :form)))
                            (NIL :(form)list))) (v' :(form)list))))))))
                   (\(v :form).
                    (\(v' :(form)list).
                     (((?) :(form->bool)->bool)
                      (\(_ :form).
                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                         (((GEQ :form->form->bool) (_ :form))
                          (v :form)))
                        (((GEQ :(form)list->(form)list->bool)
                          (NIL :(form)list)) (v' :(form)list)))))))))))
               (w :(form)list)))) (((Box) :form->form) (q :form)))) [52]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (MATCH_MP_TAC GL_imp_trans),11,10,9,8,7,6,5,15,51;
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((==>) :bool->bool->bool)
                (((MEM :form->(form)list->bool) (q :form))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (((Box) :form->form) (c :form)))
                               (NIL :(form)list))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))))
               (((MEM :form->(form)list->bool) (q :form))
                (w :(form)list))))))
           ((|-- :form->bool)
            ((((-->) :form->form->form)
              ((CONJLIST :(form)list->form)
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (((Box) :form->form) (c :form)))
                             (NIL :(form)list))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list)))) (((Box) :form->form) (q :form))))) [53]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 2 (CONJ_TAC),11,10,9,8,7,6,5,15,18,52;
          ((((/\) :bool->bool->bool)
            (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
             (w :(form)list)))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((==>) :bool->bool->bool)
                 (((MEM :form->(form)list->bool) (q :form))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list))))
                (((MEM :form->(form)list->bool) (q :form))
                 (w :(form)list))))))
            ((((/\) :bool->bool->bool)
              ((((SUBFORMULA) :form->form->bool)
                (((Box) :form->form) (q :form))) (p :form)))
             ((|-- :form->bool)
              ((((-->) :form->form->form)
                ((CONJLIST :(form)list->form)
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (((Box) :form->form) (c :form)))
                               (NIL :(form)list))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list)))) (((Box) :form->form) (q :form))))))) [54]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (ASM_REWRITE_TAC []),11,10,9,8,7,6,5,15,53;
          ?(p:form) (A:(form)list).
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (w:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (A:(form)list)
                   ==> (MEM:form->(form)list->bool) (q:form)
                       (w:(form)list)) /\
              Box (q:form) SUBFORMULA (p:form) /\
              (|-- :form->bool)
              ((CONJLIST:(form)list->form) (A:(form)list) -->
               Box (q:form)) [55]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "p:form";
  parse_term "FLATMAP (\\x. match x with Box c -> [Box c] | _ -> []) w"]),11,10,9,8,7,6,5,15,54;
        qed
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "incons"] 1 (MATCH_MP_TAC MAXIMAL_CONSISTENT_LEMMA),11,10,9,8,7,6,5,15,55;
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           (((MEM :form->(form)list->bool)
             (((Box) :form->form) (q :form))) (w :(form)list))))
         ((CONSISTENT :(form)list->bool)
          (((CONS :form->(form)list->(form)list)
            (((Not) :form->form) (q :form)))
           (((CONS :form->(form)list->(form)list)
             (((Box) :form->form) (q :form)))
            (((FLATMAP :(form->(form)list)->(form)list->(form)list)
              (\(x :form).
               (((_MATCH :form->(form->(form)list->bool)->(form)list)
                 (x :form))
                (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                  (\(v :form).
                   (\(v' :(form)list).
                    (((?) :(form->bool)->bool)
                     (\(c :form).
                      (((_UNGUARDED_PATTERN :bool->bool->bool)
                        (((GEQ :form->form->bool)
                          (((Box) :form->form) (c :form))) (v :form)))
                       (((GEQ :(form)list->(form)list->bool)
                         (((CONS :form->(form)list->(form)list)
                           (c :form))
                          (((CONS :form->(form)list->(form)list)
                            (((Box) :form->form) (c :form)))
                           (NIL :(form)list)))) (v' :(form)list))))))))
                 (\(v :form).
                  (\(v' :(form)list).
                   (((?) :(form->bool)->bool)
                    (\(_ :form).
                     (((_UNGUARDED_PATTERN :bool->bool->bool)
                       (((GEQ :form->form->bool) (_ :form)) (v :form)))
                      (((GEQ :(form)list->(form)list->bool)
                        (NIL :(form)list)) (v' :(form)list)))))))))))
             (w :(form)list)))))) [56]
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"] 1 (REWRITE_TAC [CONSISTENT; CONTRAPOS_THM]),11,10,9,8,7,6,5,14;
        ((CONSISTENT :(form)list->bool)
         (((CONS :form->(form)list->(form)list)
           (((Not) :form->form) (q :form)))
          (((CONS :form->(form)list->(form)list)
            (((Box) :form->form) (q :form)))
           (((FLATMAP :(form->(form)list)->(form)list->(form)list)
             (\(x :form).
              (((_MATCH :form->(form->(form)list->bool)->(form)list)
                (x :form))
               (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                 (\(v :form).
                  (\(v' :(form)list).
                   (((?) :(form->bool)->bool)
                    (\(c :form).
                     (((_UNGUARDED_PATTERN :bool->bool->bool)
                       (((GEQ :form->form->bool)
                         (((Box) :form->form) (c :form))) (v :form)))
                      (((GEQ :(form)list->(form)list->bool)
                        (((CONS :form->(form)list->(form)list)
                          (c :form))
                         (((CONS :form->(form)list->(form)list)
                           (((Box) :form->form) (c :form)))
                          (NIL :(form)list)))) (v' :(form)list))))))))
                (\(v :form).
                 (\(v' :(form)list).
                  (((?) :(form->bool)->bool)
                   (\(_ :form).
                    (((_UNGUARDED_PATTERN :bool->bool->bool)
                      (((GEQ :form->form->bool) (_ :form)) (v :form)))
                     (((GEQ :(form)list->(form)list->bool)
                       (NIL :(form)list)) (v' :(form)list)))))))))))
            (w :(form)list))))) [57]
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"] 1 (REMOVE_THEN "contra" MP_TAC),11,10,9,8,7,6,5,13,56;
        ((((==>) :bool->bool->bool)
          ((CONSISTENT :(form)list->bool)
           (((CONS :form->(form)list->(form)list)
             (((Not) :form->form) (q :form)))
            (((CONS :form->(form)list->(form)list)
              (((Box) :form->form) (q :form)))
             (((FLATMAP :(form->(form)list)->(form)list->(form)list)
               (\(x :form).
                (((_MATCH :form->(form->(form)list->bool)->(form)list)
                  (x :form))
                 (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                   (\(v :form).
                    (\(v' :(form)list).
                     (((?) :(form->bool)->bool)
                      (\(c :form).
                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                         (((GEQ :form->form->bool)
                           (((Box) :form->form) (c :form))) (v :form)))
                        (((GEQ :(form)list->(form)list->bool)
                          (((CONS :form->(form)list->(form)list)
                            (c :form))
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (c :form)))
                            (NIL :(form)list)))) (v' :(form)list))))))))
                  (\(v :form).
                   (\(v' :(form)list).
                    (((?) :(form->bool)->bool)
                     (\(_ :form).
                      (((_UNGUARDED_PATTERN :bool->bool->bool)
                        (((GEQ :form->form->bool) (_ :form)) (v :form)))
                       (((GEQ :(form)list->(form)list->bool)
                         (NIL :(form)list)) (v' :(form)list)))))))))))
              (w :(form)list))))))
         (((?) :((form)list->bool)->bool)
          (\(x :(form)list).
           (((~) :bool->bool)
            ((((==>) :bool->bool->bool)
              ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                 (p :form)) (w :(form)list)) (x :(form)list)))
             (((MEM :form->(form)list->bool) (q :form))
              (x :(form)list))))))) [58]
        proof
          assume ((CONSISTENT :(form)list->bool)
                  (((CONS :form->(form)list->(form)list)
                    (((Not) :form->form) (q :form)))
                   (((CONS :form->(form)list->(form)list)
                     (((Box) :form->form) (q :form)))
                    (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                      (\(x :form).
                       (((_MATCH :form->(form->(form)list->bool)->(form)list)
                         (x :form))
                        (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(c :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool)
                                  (((Box) :form->form) (c :form)))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (((CONS :form->(form)list->(form)list)
                                   (c :form))
                                  (((CONS :form->(form)list->(form)list)
                                    (((Box) :form->form) (c :form)))
                                   (NIL :(form)list))))
                                (v' :(form)list))))))))
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(_ :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool) (_ :form))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (NIL :(form)list)) (v' :(form)list)))))))))))
                     (w :(form)list))))) [59];
          (((!) :(form->bool)->bool)
           (\(q' :form).
            ((((==>) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :form->form->bool) (q' :form))
                 (((Not) :form->form) (q :form))))
               ((((\/) :bool->bool->bool)
                 ((((=) :form->form->bool) (q' :form))
                  (((Box) :form->form) (q :form))))
                (((MEM :form->(form)list->bool) (q' :form))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))))))
             ((((SUBSENTENCE) :form->form->bool) (q' :form)) (p :form))))) [60]
          proof
            let q' be form;
            (q':form) = Not (q:form) ==> (q':form) SUBSENTENCE (p:form) [61]
            proof
              assume (q':form) = Not (q:form) [62];
              (q:form) SUBFORMULA (p:form) [63]
                by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (HYP MESON_TAC "boxq"
  [SUBFORMULA_TRANS; SUBFORMULA_INVERSION; SUBFORMULA_REFL]),11,10,9,8,7,6,5,13,59;
              Not (q:form) SUBSENTENCE (p:form) [64]
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (MATCH_MP_TAC SUBFORMULA_IMP_NEG_SUBSENTENCE),11,10,9,8,7,6,5,13,59,63;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)),11,10,9,8,7,6,5,13,59,62,64;
            (q':form) = Box (q:form) ==> (q':form) SUBSENTENCE (p:form) [65]
            proof
              assume (q':form) = Box (q:form) [66];
              Box (q:form) SUBSENTENCE (p:form) [67]
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (MATCH_MP_TAC SUBFORMULA_IMP_SUBSENTENCE),11,10,9,8,7,6,5,13,59,5;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)),11,10,9,8,7,6,5,13,59,66,67;
            ((((==>) :bool->bool->bool)
              (((MEM :form->(form)list->bool) (q' :form))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list))))
             ((((SUBSENTENCE) :form->form->bool) (q' :form)) (p :form))) [68]
            proof
              assume (((MEM :form->(form)list->bool) (q' :form))
                      (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                        (\(x :form).
                         (((_MATCH :form->(form->(form)list->bool)->(form)list)
                           (x :form))
                          (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(c :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool)
                                    (((Box) :form->form) (c :form)))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (((CONS :form->(form)list->(form)list)
                                     (c :form))
                                    (((CONS :form->(form)list->(form)list)
                                      (((Box) :form->form) (c :form)))
                                     (NIL :(form)list))))
                                  (v' :(form)list))))))))
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(_ :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool) (_ :form))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (NIL :(form)list)) (v' :(form)list)))))))))))
                       (w :(form)list))) [69];
              (((!) :(form->bool)->bool)
               (\(y :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (y :form))
                     (w :(form)list)))
                   (((MEM :form->(form)list->bool) (q' :form))
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (y :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list))))))))))))
                 ((((SUBSENTENCE) :form->form->bool) (q' :form))
                  (p :form))))) [70]
              proof
                let y be form;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (False :form))
                     (w :(form)list)))
                   (((MEM :form->(form)list->bool) (q' :form))
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (False :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list))))))))))))
                 ((((SUBSENTENCE) :form->form->bool) (q' :form))
                  (p :form))) [71]
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (True :form))
                     (w :(form)list)))
                   (((MEM :form->(form)list->bool) (q' :form))
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (True :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list))))))))))))
                 ((((SUBSENTENCE) :form->form->bool) (q' :form))
                  (p :form))) [72]
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :((char)list->bool)->bool)
                 (\(a :(char)list).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((MEM :form->(form)list->bool)
                        ((Atom :(char)list->form) (a :(char)list)))
                       (w :(form)list)))
                     (((MEM :form->(form)list->bool) (q' :form))
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        ((Atom :(char)list->form) (a :(char)list)))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list))))))))))))
                   ((((SUBSENTENCE) :form->form->bool) (q' :form))
                    (p :form))))) [73]
                proof
                  let a be (char)list;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((MEM :form->(form)list->bool)
                        (((Not) :form->form) (a :form)))
                       (w :(form)list)))
                     (((MEM :form->(form)list->bool) (q' :form))
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (((Not) :form->form) (a :form)))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list))))))))))))
                   ((((SUBSENTENCE) :form->form->bool) (q' :form))
                    (p :form))))) [74]
                proof
                  let a be form;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((MEM :form->(form)list->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))) (w :(form)list)))
                       (((MEM :form->(form)list->bool) (q' :form))
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list))))))))))))
                     ((((SUBSENTENCE) :form->form->bool) (q' :form))
                      (p :form))))))) [75]
                proof
                  let a0 a1 be form;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((MEM :form->(form)list->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))) (w :(form)list)))
                       (((MEM :form->(form)list->bool) (q' :form))
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list))))))))))))
                     ((((SUBSENTENCE) :form->form->bool) (q' :form))
                      (p :form))))))) [76]
                proof
                  let a0 a1 be form;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((MEM :form->(form)list->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))) (w :(form)list)))
                       (((MEM :form->(form)list->bool) (q' :form))
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list))))))))))))
                     ((((SUBSENTENCE) :form->form->bool) (q' :form))
                      (p :form))))))) [77]
                proof
                  let a0 a1 be form;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((MEM :form->(form)list->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))) (w :(form)list)))
                       (((MEM :form->(form)list->bool) (q' :form))
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list))))))))))))
                     ((((SUBSENTENCE) :form->form->bool) (q' :form))
                      (p :form))))))) [78]
                proof
                  let a0 a1 be form;
                qed
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59;
                (((!) :(form->bool)->bool)
                 (\(a :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((MEM :form->(form)list->bool)
                        (((Box) :form->form) (a :form)))
                       (w :(form)list)))
                     (((MEM :form->(form)list->bool) (q' :form))
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (((Box) :form->form) (a :form)))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list))))))))))))
                   ((((SUBSENTENCE) :form->form->bool) (q' :form))
                    (p :form))))) [79]
                proof
                  let a be form;
                  (q':form) = (a:form)
                  ==> (MEM:form->(form)list->bool) (Box (a:form))
                      (w:(form)list)
                  ==> (q':form) SUBSENTENCE (p:form) [80]
                  proof
                    assume (q':form) = (a:form) [81];
                    assume (MEM:form->(form)list->bool) (Box (a:form))
                           (w:(form)list) [82];
                    (MEM:form->(form)list->bool) (Box (a:form))
                    (w:(form)list)
                    ==> Box (a:form) SUBSENTENCE (p:form) [83]
                      by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (HYP MESON_TAC "subw" []),11,10,9,8,7,6,5,13,59;
                    Box (a:form) SUBSENTENCE (p:form) [84]
                      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (POP_ASSUM MP_TAC),11,10,9,8,7,6,5,13,59,82,83;
                    Box (a:form) SUBSENTENCE (p:form)
                    ==> (a:form) SUBFORMULA (p:form) [85]
                    proof
                      assume Box (a:form) SUBSENTENCE (p:form) [86];
                      Box (a:form) SUBFORMULA (p:form)
                      ==> (a:form) SUBFORMULA (p:form) [87]
                      proof
                        assume Box (a:form) SUBFORMULA (p:form) [88];
                        (a:form) SUBFORMULA Box (a:form) [89]
                          by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; "rmk"] (MESON_TAC [SUBFORMULA_INVERSION; SUBFORMULA_REFL]),11,10,9,8,7,6,5,13,59,82,88;
                        (a:form) SUBFORMULA Box (a:form) /\
                        Box (a:form) SUBFORMULA (p:form) [90]
                          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; "rmk"] 1 (ASM_REWRITE_TAC []),11,10,9,8,7,6,5,13,59,82,88,89;
                      qed
                        by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; "rmk"] 1 (TRANS_TAC SUBFORMULA_TRANS (parse_term "Box a")),11,10,9,8,7,6,5,13,59,82,88,90;
                      (a:form) SUBFORMULA (p:form) [91]
                        by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; "rmk"] 1 (HYP_TAC "rmk" (REWRITE_RULE [SUBSENTENCE_CASES; distinctness "form"])),11,10,9,8,7,6,5,13,59,82,86,87;
                    qed
                      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; "rmk"] 1 (ALL_TAC),11,10,9,8,7,6,5,13,59,82,86,91;
                    (a:form) SUBFORMULA (p:form) [92]
                      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 2 (CLAIM_TAC "rmk" (parse_term "Box a SUBSENTENCE p")),11,10,9,8,7,6,5,13,59,82,84,85;
                    (a:form) SUBSENTENCE (p:form) [93]
                      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (MATCH_MP_TAC SUBFORMULA_IMP_SUBSENTENCE),11,10,9,8,7,6,5,13,59,82,92;
                  qed
                    by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; ""] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),11,10,9,8,7,6,5,13,59,82,81,93;
                  (q':form) = Box (a:form)
                  ==> (MEM:form->(form)list->bool) (Box (a:form))
                      (w:(form)list)
                  ==> (q':form) SUBSENTENCE (p:form) [94]
                  proof
                    assume (q':form) = Box (a:form) [95];
                    assume (MEM:form->(form)list->bool) (Box (a:form))
                           (w:(form)list) [96];
                    (MEM:form->(form)list->bool) (Box (a:form))
                    (w:(form)list)
                    ==> Box (a:form) SUBSENTENCE (p:form) [97]
                      by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] (HYP MESON_TAC "subw" []),11,10,9,8,7,6,5,13,59;
                    Box (a:form) SUBSENTENCE (p:form) [98]
                      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (POP_ASSUM MP_TAC),11,10,9,8,7,6,5,13,59,96,97;
                  qed
                    by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""; ""] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),11,10,9,8,7,6,5,13,59,96,95,98;
                  (MEM:form->(form)list->bool) (Box (a:form))
                  (w:(form)list) /\
                  ((q':form) = (a:form) \/ (q':form) = Box (a:form))
                  ==> (q':form) SUBSENTENCE (p:form) [99]
                    by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 2 (STRIP_TAC),11,10,9,8,7,6,5,13,59,80,94;
                qed
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,99;
              qed
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 9 (exec_tactic "STRUCT_CASES_TAC (SPEC (parse_term \"y:form\") (cases \"form\"))"),11,10,9,8,7,6,5,13,59,71,72,73,74,75,76,77,78,79;
              (q':form) SUBSENTENCE (p:form) [100]
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (POP_ASSUM ((o) (DESTRUCT_TAC "@y. +") (REWRITE_RULE [MEM_FLATMAP]))),11,10,9,8,7,6,5,13,59,69,70;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)),11,10,9,8,7,6,5,13,59,69,100;
          qed
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 3 (STRIP_TAC),11,10,9,8,7,6,5,13,59,61,65,68;
          ((((/\) :bool->bool->bool)
            ((CONSISTENT :(form)list->bool)
             (((CONS :form->(form)list->(form)list)
               (((Not) :form->form) (q :form)))
              (((CONS :form->(form)list->(form)list)
                (((Box) :form->form) (q :form)))
               (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                 (\(x :form).
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (x :form))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list)))))))))))
                (w :(form)list))))))
           (((!) :(form->bool)->bool)
            (\(q' :form).
             ((((==>) :bool->bool->bool)
               (((MEM :form->(form)list->bool) (q' :form))
                (((CONS :form->(form)list->(form)list)
                  (((Not) :form->form) (q :form)))
                 (((CONS :form->(form)list->(form)list)
                   (((Box) :form->form) (q :form)))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (c :form))
                                (((CONS :form->(form)list->(form)list)
                                  (((Box) :form->form) (c :form)))
                                 (NIL :(form)list)))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list))))))
              ((((SUBSENTENCE) :form->form->bool) (q' :form))
               (p :form)))))) [101]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (ASM_REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,60;
          (((!) :((form)list->bool)->bool)
           (\(X :(form)list).
            ((((==>) :bool->bool->bool)
              ((((SUBLIST) :(form)list->(form)list->bool)
                (((CONS :form->(form)list->(form)list)
                  (((Not) :form->form) (q :form)))
                 (((CONS :form->(form)list->(form)list)
                   (((Box) :form->form) (q :form)))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (c :form))
                                (((CONS :form->(form)list->(form)list)
                                  (((Box) :form->form) (c :form)))
                                 (NIL :(form)list)))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list))))) (X :(form)list)))
             ((((==>) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((==>) :bool->bool->bool)
                   (((MEM :form->(form)list->bool) (q :form))
                    (X :(form)list)))
                  ((((SUBSENTENCE) :form->form->bool) (q :form))
                   (p :form))))))
              ((((==>) :bool->bool->bool)
                (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                  (p :form)) (X :(form)list)))
               (((?) :((form)list->bool)->bool)
                (\(x :(form)list).
                 (((~) :bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                       (p :form)) (w :(form)list)) (x :(form)list)))
                   (((MEM :form->(form)list->bool) (q :form))
                    (x :(form)list))))))))))) [102]
          proof
            let X be (form)list;
            assume ((((SUBLIST) :(form)list->(form)list->bool)
                     (((CONS :form->(form)list->(form)list)
                       (((Not) :form->form) (q :form)))
                      (((CONS :form->(form)list->(form)list)
                        (((Box) :form->form) (q :form)))
                       (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                         (\(x :form).
                          (((_MATCH :form->(form->(form)list->bool)->(form)list)
                            (x :form))
                           (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                             (\(v :form).
                              (\(v' :(form)list).
                               (((?) :(form->bool)->bool)
                                (\(c :form).
                                 (((_UNGUARDED_PATTERN :bool->bool->bool)
                                   (((GEQ :form->form->bool)
                                     (((Box) :form->form) (c :form)))
                                    (v :form)))
                                  (((GEQ :(form)list->(form)list->bool)
                                    (((CONS :form->(form)list->(form)list)
                                      (c :form))
                                     (((CONS :form->(form)list->(form)list)
                                       (((Box) :form->form) (c :form)))
                                      (NIL :(form)list))))
                                   (v' :(form)list))))))))
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(_ :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool) (_ :form))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (NIL :(form)list)) (v' :(form)list)))))))))))
                        (w :(form)list))))) (X :(form)list)) [103];
            assume !(q:form).
                       (MEM:form->(form)list->bool) (q:form)
                       (X:(form)list)
                       ==> (q:form) SUBSENTENCE (p:form) [104];
            assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (X:(form)list) [105];
            !(B:form).
                (MEM:form->(form)list->bool) (Box (B:form))
                (w:(form)list)
                ==> (MEM:form->(form)list->bool) (Box (B:form))
                    (X:(form)list) /\
                    (MEM:form->(form)list->bool) (B:form)
                    (X:(form)list) [106]
            proof
              let B be form;
              assume (MEM:form->(form)list->bool) (Box (B:form))
                     (w:(form)list) [107];
              ((((==>) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(x :form).
                  ((((==>) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (x :form))
                     (((CONS :form->(form)list->(form)list)
                       (((Not) :form->form) (q :form)))
                      (((CONS :form->(form)list->(form)list)
                        (((Box) :form->form) (q :form)))
                       (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                         (\(x :form).
                          (((_MATCH :form->(form->(form)list->bool)->(form)list)
                            (x :form))
                           (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                             (\(v :form).
                              (\(v' :(form)list).
                               (((?) :(form->bool)->bool)
                                (\(c :form).
                                 (((_UNGUARDED_PATTERN :bool->bool->bool)
                                   (((GEQ :form->form->bool)
                                     (((Box) :form->form) (c :form)))
                                    (v :form)))
                                  (((GEQ :(form)list->(form)list->bool)
                                    (((CONS :form->(form)list->(form)list)
                                      (c :form))
                                     (((CONS :form->(form)list->(form)list)
                                       (((Box) :form->form) (c :form)))
                                      (NIL :(form)list))))
                                   (v' :(form)list))))))))
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(_ :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool) (_ :form))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (NIL :(form)list)) (v' :(form)list)))))))))))
                        (w :(form)list))))))
                   (((MEM :form->(form)list->bool) (x :form))
                    (X :(form)list))))))
               ((((/\) :bool->bool->bool)
                 (((MEM :form->(form)list->bool)
                   (((Box) :form->form) (B :form))) (X :(form)list)))
                (((MEM :form->(form)list->bool) (B :form))
                 (X :(form)list)))) [108]
              proof
                assume (((!) :(form->bool)->bool)
                        (\(x :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (x :form))
                            (((CONS :form->(form)list->(form)list)
                              (((Not) :form->form) (q :form)))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (q :form)))
                              (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                                (\(x :form).
                                 (((_MATCH :form->(form->(form)list->bool)->(form)list)
                                   (x :form))
                                  (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                                    (\(v :form).
                                     (\(v' :(form)list).
                                      (((?) :(form->bool)->bool)
                                       (\(c :form).
                                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                                          (((GEQ :form->form->bool)
                                            (((Box) :form->form)
                                             (c :form))) (v :form)))
                                         (((GEQ :(form)list->(form)list->bool)
                                           (((CONS :form->(form)list->(form)list)
                                             (c :form))
                                            (((CONS :form->(form)list->(form)list)
                                              (((Box) :form->form)
                                               (c :form)))
                                             (NIL :(form)list))))
                                          (v' :(form)list))))))))
                                   (\(v :form).
                                    (\(v' :(form)list).
                                     (((?) :(form->bool)->bool)
                                      (\(_ :form).
                                       (((_UNGUARDED_PATTERN :bool->bool->bool)
                                         (((GEQ :form->form->bool)
                                           (_ :form)) (v :form)))
                                        (((GEQ :(form)list->(form)list->bool)
                                          (NIL :(form)list))
                                         (v' :(form)list)))))))))))
                               (w :(form)list))))))
                          (((MEM :form->(form)list->bool) (x :form))
                           (X :(form)list))))) [109];
                ((((/\) :bool->bool->bool)
                  (((MEM :form->(form)list->bool)
                    (((Box) :form->form) (B :form))) (w :(form)list)))
                 (((MEM :form->(form)list->bool)
                   (((Box) :form->form) (B :form)))
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (((Box) :form->form) (B :form)))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list))))))))))) [110]
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] (ASM_REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,105,104,107;
                (((?) :(form->bool)->bool)
                 (\(y :form).
                  ((((/\) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (y :form))
                     (w :(form)list)))
                   (((MEM :form->(form)list->bool)
                     (((Box) :form->form) (B :form)))
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (y :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list))))))))))))) [111]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (EXISTS_TAC (parse_term "Box B")),11,10,9,8,7,6,5,13,59,105,104,107,110;
                (((MEM :form->(form)list->bool)
                  (((Box) :form->form) (B :form)))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))) [112]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (REWRITE_TAC [MEM_FLATMAP]),11,10,9,8,7,6,5,13,59,105,104,107,111;
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (B :form)) (q :form)))
                 (((MEM :form->(form)list->bool)
                   (((Box) :form->form) (B :form)))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (c :form))
                                (((CONS :form->(form)list->(form)list)
                                  (((Box) :form->form) (c :form)))
                                 (NIL :(form)list)))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list)))) [113]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (DISJ2_TAC),11,10,9,8,7,6,5,13,59,105,104,107,112;
                (((MEM :form->(form)list->bool)
                  (((Box) :form->form) (B :form)))
                 (((CONS :form->(form)list->(form)list)
                   (((Not) :form->form) (q :form)))
                  (((CONS :form->(form)list->(form)list)
                    (((Box) :form->form) (q :form)))
                   (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                     (\(x :form).
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (x :form))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list)))))))))))
                    (w :(form)list))))) [114]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (REWRITE_TAC [MEM; distinctness "form"; injectivity "form"]),11,10,9,8,7,6,5,13,59,105,104,107,113;
                (MEM:form->(form)list->bool) (Box (B:form))
                (X:(form)list) [115]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"; "subl"] 1 (REMOVE_THEN "subl" MATCH_MP_TAC),11,10,9,8,7,6,5,13,59,105,104,107,109,114;
                ((((/\) :bool->bool->bool)
                  (((MEM :form->(form)list->bool)
                    (((Box) :form->form) (B :form))) (w :(form)list)))
                 (((MEM :form->(form)list->bool) (B :form))
                  (((_MATCH :form->(form->(form)list->bool)->(form)list)
                    (((Box) :form->form) (B :form)))
                   (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                     (\(v :form).
                      (\(v' :(form)list).
                       (((?) :(form->bool)->bool)
                        (\(c :form).
                         (((_UNGUARDED_PATTERN :bool->bool->bool)
                           (((GEQ :form->form->bool)
                             (((Box) :form->form) (c :form)))
                            (v :form)))
                          (((GEQ :(form)list->(form)list->bool)
                            (((CONS :form->(form)list->(form)list)
                              (c :form))
                             (((CONS :form->(form)list->(form)list)
                               (((Box) :form->form) (c :form)))
                              (NIL :(form)list)))) (v' :(form)list))))))))
                    (\(v :form).
                     (\(v' :(form)list).
                      (((?) :(form->bool)->bool)
                       (\(_ :form).
                        (((_UNGUARDED_PATTERN :bool->bool->bool)
                          (((GEQ :form->form->bool) (_ :form))
                           (v :form)))
                         (((GEQ :(form)list->(form)list->bool)
                           (NIL :(form)list)) (v' :(form)list))))))))))) [116]
                  by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] (ASM_REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,105,104,107;
                (((?) :(form->bool)->bool)
                 (\(y :form).
                  ((((/\) :bool->bool->bool)
                    (((MEM :form->(form)list->bool) (y :form))
                     (w :(form)list)))
                   (((MEM :form->(form)list->bool) (B :form))
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (y :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list))))))))))))) [117]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (EXISTS_TAC (parse_term "Box B")),11,10,9,8,7,6,5,13,59,105,104,107,116;
                (((MEM :form->(form)list->bool) (B :form))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))) [118]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (REWRITE_TAC [MEM_FLATMAP]),11,10,9,8,7,6,5,13,59,105,104,107,117;
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (B :form))
                   (((Box) :form->form) (q :form))))
                 (((MEM :form->(form)list->bool) (B :form))
                  (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                    (\(x :form).
                     (((_MATCH :form->(form->(form)list->bool)->(form)list)
                       (x :form))
                      (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(c :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool)
                                (((Box) :form->form) (c :form)))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (((CONS :form->(form)list->(form)list)
                                 (c :form))
                                (((CONS :form->(form)list->(form)list)
                                  (((Box) :form->form) (c :form)))
                                 (NIL :(form)list)))) (v' :(form)list))))))))
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(_ :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool) (_ :form))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (NIL :(form)list)) (v' :(form)list)))))))))))
                   (w :(form)list)))) [119]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (DISJ2_TAC),11,10,9,8,7,6,5,13,59,105,104,107,118;
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (B :form))
                   (((Not) :form->form) (q :form))))
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (B :form))
                    (((Box) :form->form) (q :form))))
                  (((MEM :form->(form)list->bool) (B :form))
                   (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                     (\(x :form).
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (x :form))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list)))))))))))
                    (w :(form)list))))) [120]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (DISJ2_TAC),11,10,9,8,7,6,5,13,59,105,104,107,119;
                (((MEM :form->(form)list->bool) (B :form))
                 (((CONS :form->(form)list->(form)list)
                   (((Not) :form->form) (q :form)))
                  (((CONS :form->(form)list->(form)list)
                    (((Box) :form->form) (q :form)))
                   (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                     (\(x :form).
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (x :form))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list)))))))))))
                    (w :(form)list))))) [121]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"] 1 (REWRITE_TAC [MEM; distinctness "form"; injectivity "form"]),11,10,9,8,7,6,5,13,59,105,104,107,120;
                (MEM:form->(form)list->bool) (B:form) (X:(form)list) [122]
                  by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"; "subl"] 1 (REMOVE_THEN "subl" MATCH_MP_TAC),11,10,9,8,7,6,5,13,59,105,104,107,109,121;
              qed
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "B"; "subl"] 2 (CONJ_TAC),11,10,9,8,7,6,5,13,59,105,104,107,109,115,122;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"; "B"] 1 (HYP_TAC "subl" (REWRITE_RULE [SUBLIST])),11,10,9,8,7,6,5,13,59,105,104,103,107,108;
            ((((==>) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(x :form).
                ((((==>) :bool->bool->bool)
                  (((MEM :form->(form)list->bool) (x :form))
                   (((CONS :form->(form)list->(form)list)
                     (((Not) :form->form) (q :form)))
                    (((CONS :form->(form)list->(form)list)
                      (((Box) :form->form) (q :form)))
                     (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                       (\(x :form).
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          (x :form))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list)))))))))))
                      (w :(form)list))))))
                 (((MEM :form->(form)list->bool) (x :form))
                  (X :(form)list))))))
             ((((/\) :bool->bool->bool)
               (((MEM :form->(form)list->bool)
                 (((Box) :form->form) (q :form))) (X :(form)list)))
              (((MEM :form->(form)list->bool)
                (((Not) :form->form) (((Box) :form->form) (q :form))))
               (w :(form)list)))) [123]
            proof
              assume (((!) :(form->bool)->bool)
                      (\(x :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (x :form))
                          (((CONS :form->(form)list->(form)list)
                            (((Not) :form->form) (q :form)))
                           (((CONS :form->(form)list->(form)list)
                             (((Box) :form->form) (q :form)))
                            (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                              (\(x :form).
                               (((_MATCH :form->(form->(form)list->bool)->(form)list)
                                 (x :form))
                                (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                                  (\(v :form).
                                   (\(v' :(form)list).
                                    (((?) :(form->bool)->bool)
                                     (\(c :form).
                                      (((_UNGUARDED_PATTERN :bool->bool->bool)
                                        (((GEQ :form->form->bool)
                                          (((Box) :form->form)
                                           (c :form))) (v :form)))
                                       (((GEQ :(form)list->(form)list->bool)
                                         (((CONS :form->(form)list->(form)list)
                                           (c :form))
                                          (((CONS :form->(form)list->(form)list)
                                            (((Box) :form->form)
                                             (c :form)))
                                           (NIL :(form)list))))
                                        (v' :(form)list))))))))
                                 (\(v :form).
                                  (\(v' :(form)list).
                                   (((?) :(form->bool)->bool)
                                    (\(_ :form).
                                     (((_UNGUARDED_PATTERN :bool->bool->bool)
                                       (((GEQ :form->form->bool)
                                         (_ :form)) (v :form)))
                                      (((GEQ :(form)list->(form)list->bool)
                                        (NIL :(form)list))
                                       (v' :(form)list)))))))))))
                             (w :(form)list))))))
                        (((MEM :form->(form)list->bool) (x :form))
                         (X :(form)list))))) [124];
              (((MEM :form->(form)list->bool)
                (((Box) :form->form) (q :form)))
               (((CONS :form->(form)list->(form)list)
                 (((Not) :form->form) (q :form)))
                (((CONS :form->(form)list->(form)list)
                  (((Box) :form->form) (q :form)))
                 (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                   (\(x :form).
                    (((_MATCH :form->(form->(form)list->bool)->(form)list)
                      (x :form))
                     (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                       (\(v :form).
                        (\(v' :(form)list).
                         (((?) :(form->bool)->bool)
                          (\(c :form).
                           (((_UNGUARDED_PATTERN :bool->bool->bool)
                             (((GEQ :form->form->bool)
                               (((Box) :form->form) (c :form)))
                              (v :form)))
                            (((GEQ :(form)list->(form)list->bool)
                              (((CONS :form->(form)list->(form)list)
                                (c :form))
                               (((CONS :form->(form)list->(form)list)
                                 (((Box) :form->form) (c :form)))
                                (NIL :(form)list)))) (v' :(form)list))))))))
                      (\(v :form).
                       (\(v' :(form)list).
                        (((?) :(form->bool)->bool)
                         (\(_ :form).
                          (((_UNGUARDED_PATTERN :bool->bool->bool)
                            (((GEQ :form->form->bool) (_ :form))
                             (v :form)))
                           (((GEQ :(form)list->(form)list->bool)
                             (NIL :(form)list)) (v' :(form)list)))))))))))
                  (w :(form)list))))) [125]
                by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,105,104;
              (MEM:form->(form)list->bool) (Box (q:form))
              (X:(form)list) [126]
                by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (REMOVE_THEN "subl" MATCH_MP_TAC),11,10,9,8,7,6,5,13,59,105,104,124,125;
              (MEM:form->(form)list->bool) (Not Box (q:form))
              (w:(form)list) [127]
                by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT_MEM_NOT]),11,10,9,8,7,6,5,13,59,105,104,124;
            qed
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 2 (CONJ_TAC),11,10,9,8,7,6,5,13,59,105,104,124,126,127;
            (MEM:form->(form)list->bool) (Box (q:form)) (X:(form)list) /\
            (MEM:form->(form)list->bool) (Not Box (q:form))
            (w:(form)list) [128]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (HYP_TAC "subl" (REWRITE_RULE [SUBLIST])),11,10,9,8,7,6,5,13,59,105,104,103,123;
            ?(E:form).
                (MEM:form->(form)list->bool) (Box (E:form))
                (X:(form)list) /\
                (MEM:form->(form)list->bool) (Not Box (E:form))
                (w:(form)list) [129]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (EXISTS_TAC (parse_term "q:form")),11,10,9,8,7,6,5,13,59,105,104,103,128;
            (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (w:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (X:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (X:(form)list)) /\
            (?(E:form).
                 (MEM:form->(form)list->bool) (Box (E:form))
                 (X:(form)list) /\
                 (MEM:form->(form)list->bool) (Not Box (E:form))
                 (w:(form)list)) [130]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 2 (CONJ_TAC),11,10,9,8,7,6,5,13,59,105,104,103,106,129;
            (q:form) SUBFORMULA Box (q:form) [131]
              by MIZ3_HOL_CONTEXT ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] (ASM_MESON_TAC [SUBFORMULA_TRANS; SUBFORMULA_INVERSION; SUBFORMULA_REFL]),11,10,9,8,7,6,5,13,59,105,104;
            (q:form) SUBFORMULA Box (q:form) /\
            Box (q:form) SUBFORMULA (p:form) [132]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (ASM_REWRITE_TAC []),11,10,9,8,7,6,5,13,59,105,104,131;
            ?(q':form).
                (q:form) SUBFORMULA (q':form) /\
                (q':form) SUBFORMULA (p:form) [133]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (EXISTS_TAC (parse_term "Box q")),11,10,9,8,7,6,5,13,59,105,104,132;
            (q:form) SUBFORMULA (p:form) [134]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (MATCH_MP_TAC SUBFORMULA_TRANS),11,10,9,8,7,6,5,13,59,105,104,133;
            (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list)
            ==> (q:form) SUBFORMULA (p:form) [135]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (INTRO_TAC "_"),11,10,9,8,7,6,5,13,59,105,104,134;
            (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list)
            ==> (MEM:form->(form)list->bool) (Not (q:form))
                (X:(form)list) /\
                (q:form) SUBFORMULA (p:form) [136]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (SIMP_TAC []),11,10,9,8,7,6,5,13,59,105,104,135;
            (MEM:form->(form)list->bool) (Not (q:form)) (X:(form)list)
            ==> ~(MEM:form->(form)list->bool) (q:form) (X:(form)list) [137]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (IMP_REWRITE_TAC [GSYM MAXIMAL_CONSISTENT_MEM_NOT]),11,10,9,8,7,6,5,13,59,105,104,136;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                (((MEM :form->(form)list->bool)
                  (((Not) :form->form) (q :form)))
                 (((CONS :form->(form)list->(form)list)
                   (((Not) :form->form) (q :form)))
                  (((CONS :form->(form)list->(form)list)
                    (((Box) :form->form) (q :form)))
                   (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                     (\(x :form).
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (x :form))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list)))))))))))
                    (w :(form)list))))))
               (((MEM :form->(form)list->bool)
                 (((Not) :form->form) (q :form))) (X :(form)list))))
             (((~) :bool->bool)
              (((MEM :form->(form)list->bool) (q :form))
               (X :(form)list)))) [138]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"] 1 (REWRITE_TAC [MEM]),11,10,9,8,7,6,5,13,59,105,104,137;
            ~(MEM:form->(form)list->bool) (q:form) (X:(form)list) [139]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (HYP_TAC "subl: +" ((o) (SPEC (parse_term "Not q")) (REWRITE_RULE [SUBLIST]))),11,10,9,8,7,6,5,13,59,105,104,103,138;
            ((!(B:form).
                  (MEM:form->(form)list->bool) (Box (B:form))
                  (w:(form)list)
                  ==> (MEM:form->(form)list->bool) (Box (B:form))
                      (X:(form)list) /\
                      (MEM:form->(form)list->bool) (B:form)
                      (X:(form)list)) /\
             (?(E:form).
                  (MEM:form->(form)list->bool) (Box (E:form))
                  (X:(form)list) /\
                  (MEM:form->(form)list->bool) (Not Box (E:form))
                  (w:(form)list))) /\
            ~(MEM:form->(form)list->bool) (q:form) (X:(form)list) [140]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 2 (CONJ_TAC),11,10,9,8,7,6,5,13,59,105,104,103,130,139;
            ~((GL_STANDARD_REL:form->(form)list->(form)list->bool)
              (p:form)
              (w:(form)list)
              (X:(form)list)
              ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list)) [141]
              by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (ASM_REWRITE_TAC [GL_STANDARD_REL; NOT_IMP]),11,10,9,8,7,6,5,13,59,105,104,103,140;
          qed
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"; "maxX"; "subX"; "subl"] 1 (EXISTS_TAC (parse_term "X:form list")),11,10,9,8,7,6,5,13,59,105,104,103,141;
          ((((==>) :bool->bool->bool)
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((/\) :bool->bool->bool)
                (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                  (p :form)) (M :(form)list)))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))
                ((((SUBLIST) :(form)list->(form)list->bool)
                  (((CONS :form->(form)list->(form)list)
                    (((Not) :form->form) (q :form)))
                   (((CONS :form->(form)list->(form)list)
                     (((Box) :form->form) (q :form)))
                    (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                      (\(x :form).
                       (((_MATCH :form->(form->(form)list->bool)->(form)list)
                         (x :form))
                        (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(c :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool)
                                  (((Box) :form->form) (c :form)))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (((CONS :form->(form)list->(form)list)
                                   (c :form))
                                  (((CONS :form->(form)list->(form)list)
                                    (((Box) :form->form) (c :form)))
                                   (NIL :(form)list))))
                                (v' :(form)list))))))))
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(_ :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool) (_ :form))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (NIL :(form)list)) (v' :(form)list)))))))))))
                     (w :(form)list))))) (M :(form)list)))))))
           (((?) :((form)list->bool)->bool)
            (\(x :(form)list).
             (((~) :bool->bool)
              ((((==>) :bool->bool->bool)
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (w :(form)list)) (x :(form)list)))
               (((MEM :form->(form)list->bool) (q :form))
                (x :(form)list))))))) [142]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (INTRO_TAC "@X. maxX subX subl"),11,10,9,8,7,6,5,13,59,102;
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((CONSISTENT :(form)list->bool)
                 (((CONS :form->(form)list->(form)list)
                   (((Not) :form->form) (q :form)))
                  (((CONS :form->(form)list->(form)list)
                    (((Box) :form->form) (q :form)))
                   (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                     (\(x :form).
                      (((_MATCH :form->(form->(form)list->bool)->(form)list)
                        (x :form))
                       (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                         (\(v :form).
                          (\(v' :(form)list).
                           (((?) :(form->bool)->bool)
                            (\(c :form).
                             (((_UNGUARDED_PATTERN :bool->bool->bool)
                               (((GEQ :form->form->bool)
                                 (((Box) :form->form) (c :form)))
                                (v :form)))
                              (((GEQ :(form)list->(form)list->bool)
                                (((CONS :form->(form)list->(form)list)
                                  (c :form))
                                 (((CONS :form->(form)list->(form)list)
                                   (((Box) :form->form) (c :form)))
                                  (NIL :(form)list))))
                               (v' :(form)list))))))))
                        (\(v :form).
                         (\(v' :(form)list).
                          (((?) :(form->bool)->bool)
                           (\(_ :form).
                            (((_UNGUARDED_PATTERN :bool->bool->bool)
                              (((GEQ :form->form->bool) (_ :form))
                               (v :form)))
                             (((GEQ :(form)list->(form)list->bool)
                               (NIL :(form)list)) (v' :(form)list)))))))))))
                    (w :(form)list))))))
               (((!) :(form->bool)->bool)
                (\(q' :form).
                 ((((==>) :bool->bool->bool)
                   (((MEM :form->(form)list->bool) (q' :form))
                    (((CONS :form->(form)list->(form)list)
                      (((Not) :form->form) (q :form)))
                     (((CONS :form->(form)list->(form)list)
                       (((Box) :form->form) (q :form)))
                      (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                        (\(x :form).
                         (((_MATCH :form->(form->(form)list->bool)->(form)list)
                           (x :form))
                          (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                            (\(v :form).
                             (\(v' :(form)list).
                              (((?) :(form->bool)->bool)
                               (\(c :form).
                                (((_UNGUARDED_PATTERN :bool->bool->bool)
                                  (((GEQ :form->form->bool)
                                    (((Box) :form->form) (c :form)))
                                   (v :form)))
                                 (((GEQ :(form)list->(form)list->bool)
                                   (((CONS :form->(form)list->(form)list)
                                     (c :form))
                                    (((CONS :form->(form)list->(form)list)
                                      (((Box) :form->form) (c :form)))
                                     (NIL :(form)list))))
                                  (v' :(form)list))))))))
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(_ :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool) (_ :form))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (NIL :(form)list)) (v' :(form)list)))))))))))
                       (w :(form)list))))))
                  ((((SUBSENTENCE) :form->form->bool) (q' :form))
                   (p :form)))))))
             (((?) :((form)list->bool)->bool)
              (\(M :(form)list).
               ((((/\) :bool->bool->bool)
                 (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                   (p :form)) (M :(form)list)))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((==>) :bool->bool->bool)
                      (((MEM :form->(form)list->bool) (q :form))
                       (M :(form)list)))
                     ((((SUBSENTENCE) :form->form->bool) (q :form))
                      (p :form))))))
                 ((((SUBLIST) :(form)list->(form)list->bool)
                   (((CONS :form->(form)list->(form)list)
                     (((Not) :form->form) (q :form)))
                    (((CONS :form->(form)list->(form)list)
                      (((Box) :form->form) (q :form)))
                     (((FLATMAP :(form->(form)list)->(form)list->(form)list)
                       (\(x :form).
                        (((_MATCH :form->(form->(form)list->bool)->(form)list)
                          (x :form))
                         (((_SEQPATTERN :(form->(form)list->bool)->(form->(form)list->bool)->form->(form)list->bool)
                           (\(v :form).
                            (\(v' :(form)list).
                             (((?) :(form->bool)->bool)
                              (\(c :form).
                               (((_UNGUARDED_PATTERN :bool->bool->bool)
                                 (((GEQ :form->form->bool)
                                   (((Box) :form->form) (c :form)))
                                  (v :form)))
                                (((GEQ :(form)list->(form)list->bool)
                                  (((CONS :form->(form)list->(form)list)
                                    (c :form))
                                   (((CONS :form->(form)list->(form)list)
                                     (((Box) :form->form) (c :form)))
                                    (NIL :(form)list))))
                                 (v' :(form)list))))))))
                          (\(v :form).
                           (\(v' :(form)list).
                            (((?) :(form->bool)->bool)
                             (\(_ :form).
                              (((_UNGUARDED_PATTERN :bool->bool->bool)
                                (((GEQ :form->form->bool) (_ :form))
                                 (v :form)))
                               (((GEQ :(form)list->(form)list->bool)
                                 (NIL :(form)list)) (v' :(form)list)))))))))))
                      (w :(form)list))))) (M :(form)list))))))))
           (((?) :((form)list->bool)->bool)
            (\(x :(form)list).
             (((~) :bool->bool)
              ((((==>) :bool->bool->bool)
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (w :(form)list)) (x :(form)list)))
               (((MEM :form->(form)list->bool) (q :form))
                (x :(form)list))))))) [143]
            by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 2 (ANTS_TAC),11,10,9,8,7,6,5,13,59,101,142;
          ?(x:(form)list).
              ~((GL_STANDARD_REL:form->(form)list->(form)list->bool)
                (p:form)
                (w:(form)list)
                (x:(form)list)
                ==> (MEM:form->(form)list->bool) (q:form)
                    (x:(form)list)) [144] by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (MP_TAC
  (SPECL
     [parse_term "p:form";
     parse_term
       "CONS (Not q) (CONS (Box q)\n        (FLATMAP (\\x. match x with Box c -> [c; Box c] | _ -> []) w))"]
     EXTEND_MAXIMAL_CONSISTENT)),11,10,9,8,7,6,5,13,59,143;
        qed
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"; "consistent_X"] 1 (ALL_TAC),11,10,9,8,7,6,5,13,59,144;
        ?(x:(form)list).
            ~((GL_STANDARD_REL:form->(form)list->(form)list->bool)
              (p:form)
              (w:(form)list)
              (x:(form)list)
              ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list)) [145]
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"] 2 (CLAIM_TAC "consistent_X"
  (parse_term
     "CONSISTENT (CONS (Not q) (CONS (Box q)\n       (FLATMAP (\\x. match x with Box c -> [c; Box c] | _ -> []) w)))")),11,10,9,8,7,6,5,13,57,58;
        (!(x:(form)list).
             (GL_STANDARD_REL:form->(form)list->(form)list->bool)
             (p:form)
             (w:(form)list)
             (x:(form)list)
             ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list))
        ==> (F:bool) [146]
          by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "contra"] 1 (REWRITE_TAC [NOT_FORALL_THM]),11,10,9,8,7,6,5,13,145;
      qed
        by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "rrr"; "contra"] 1 (REMOVE_THEN "rrr" MP_TAC),11,10,9,8,7,6,5,4,13,146;
    qed
      by MIZ3_HOL_BRANCHES ["p"; "maxM"; "subM"; "maxw"; "subw"; "notp"; "boxq"; "rrr"] 1 (REFUTE_THEN (LABEL_TAC "contra")),11,10,9,8,7,6,5,4,12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "p maxM subM maxw subw notp boxq rrr"),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz});;

(* ------------------------------------------------------------------------- *)
(* Modal completeness theorem for GL.                                        *)
(* ------------------------------------------------------------------------- *)

let GL_COUNTERMODEL = Miz3_inline.prove
 (`!M p.
     ~(|-- p) /\
     MAXIMAL_CONSISTENT p M /\
     MEM (Not p) M /\
     (!q. MEM q M ==> q SUBSENTENCE p)
     ==>
     ~holds
        ({M | MAXIMAL_CONSISTENT p M /\ (!q. MEM q M ==> q SUBSENTENCE p)},
         GL_STANDARD_REL p)
        (\a w. Atom a SUBFORMULA p /\ MEM (Atom a) w)
        p M`,
  ("@binding:GL/completeness.ml:780:4:GL_COUNTERMODEL:0", {miz|!(M:(form)list) (p:form).
    ~(|-- :form->bool) (p:form) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (M:(form)list) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (M:(form)list)
         ==> (q:form) SUBSENTENCE (p:form))
    ==> ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
         ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                            (p:form)
                            (M:(form)list) /\
                            (!(q:form).
                                 (MEM:form->(form)list->bool) (q:form)
                                 (M:(form)list)
                                 ==> (q:form) SUBSENTENCE (p:form))},
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
         (\(a:(char)list) (w:(form)list).
              (Atom:(char)list->form) (a:(char)list) SUBFORMULA
              (p:form) /\
              (MEM:form->(form)list->bool)
              ((Atom:(char)list->form) (a:(char)list))
              (w:(form)list))
         (p:form)
         (M:(form)list) [1]
proof
  !(p:form) (M:(form)list).
      ~(|-- :form->bool) (p:form) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (M:(form)list) /\
      (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
           ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                              (p:form)
                              (M:(form)list) /\
                              (!(q:form).
                                   (MEM:form->(form)list->bool)
                                   (q:form)
                                   (M:(form)list)
                                   ==> (q:form) SUBSENTENCE (p:form))},
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form))
           (\(a:(char)list) (w:(form)list).
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (MEM:form->(form)list->bool)
                ((Atom:(char)list->form) (a:(char)list))
                (w:(form)list))
           (p:form)
           (M:(form)list) [2]
  proof
    let p be form;
    let M be (form)list;
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (M:(form)list)
         ==> (q:form) SUBSENTENCE (p:form))
    ==> (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list)
    ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (M:(form)list)
    ==> ~(|-- :form->bool) (p:form)
    ==> ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
         ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                            (p:form)
                            (M:(form)list) /\
                            (!(q:form).
                                 (MEM:form->(form)list->bool) (q:form)
                                 (M:(form)list)
                                 ==> (q:form) SUBSENTENCE (p:form))},
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
         (\(a:(char)list) (w:(form)list).
              (Atom:(char)list->form) (a:(char)list) SUBFORMULA
              (p:form) /\
              (MEM:form->(form)list->bool)
              ((Atom:(char)list->form) (a:(char)list))
              (w:(form)list))
         (p:form)
         (M:(form)list) [3]
    proof
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [4];
      assume (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [5];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (M:(form)list) [6];
      assume ~(|-- :form->bool) (p:form) [7];
      !(w:(form)list) (q:form).
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
          ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (w:(form)list)
          ==> Box (q:form) SUBFORMULA (p:form)
          ==> (MEM:form->(form)list->bool) (Box (q:form))
              (w:(form)list) =
              (!(x:(form)list).
                   (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w:(form)list)
                   (x:(form)list)
                   ==> (MEM:form->(form)list->bool) (q:form)
                       (x:(form)list)) [8]
      proof
        let w be (form)list;
        let q be form;
        assume !(q:form).
                   (MEM:form->(form)list->bool) (q:form) (w:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form) [9];
        assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
               (w:(form)list) [10];
        assume Box (q:form) SUBFORMULA (p:form) [11];
        (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list)
        ==> (!(x:(form)list).
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (x:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (x:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (!(B:form).
                      (MEM:form->(form)list->bool) (Box (B:form))
                      (w:(form)list)
                      ==> (MEM:form->(form)list->bool) (Box (B:form))
                          (x:(form)list) /\
                          (MEM:form->(form)list->bool) (B:form)
                          (x:(form)list)) /\
                 (?(E:form).
                      (MEM:form->(form)list->bool) (Box (E:form))
                      (x:(form)list) /\
                      (MEM:form->(form)list->bool) (Not Box (E:form))
                      (w:(form)list))
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (x:(form)list)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "boxq"; "w"; "subf"] (SIMP_TAC []),7,6,5,4,11,10,9;
        (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list)
        ==> (!(x:(form)list).
                 (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                 (p:form)
                 (w:(form)list)
                 (x:(form)list)
                 ==> (MEM:form->(form)list->bool) (q:form)
                     (x:(form)list)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "boxq"; "w"; "subf"] 1 (ASM_REWRITE_TAC [GL_STANDARD_REL]),7,6,5,4,11,10,9,12;
        (!(x:(form)list).
             (GL_STANDARD_REL:form->(form)list->(form)list->bool)
             (p:form)
             (w:(form)list)
             (x:(form)list)
             ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list))
        ==> (MEM:form->(form)list->bool) (Box (q:form)) (w:(form)list) [14]
        proof
          assume !(x:(form)list).
                     (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                     (p:form)
                     (w:(form)list)
                     (x:(form)list)
                     ==> (MEM:form->(form)list->bool) (q:form)
                         (x:(form)list) [15];
          ~(|-- :form->bool) (p:form) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (M:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
          Box (q:form) SUBFORMULA (p:form) /\
          (!(x:(form)list).
               (GL_STANDARD_REL:form->(form)list->(form)list->bool)
               (p:form)
               (w:(form)list)
               (x:(form)list)
               ==> (MEM:form->(form)list->bool) (q:form) (x:(form)list)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "boxq"; "w"; "subf"; "hp"] (ASM_REWRITE_TAC []),7,6,5,4,11,10,9,15;
          ?(p:form) (M:(form)list).
              ~(|-- :form->bool) (p:form) /\
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (M:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (M:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              (w:(form)list) /\
              (!(q:form).
                   (MEM:form->(form)list->bool) (q:form) (w:(form)list)
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (MEM:form->(form)list->bool) (Not (p:form))
              (M:(form)list) /\
              Box (q:form) SUBFORMULA (p:form) /\
              (!(x:(form)list).
                   (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w:(form)list)
                   (x:(form)list)
                   ==> (MEM:form->(form)list->bool) (q:form)
                       (x:(form)list)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "boxq"; "w"; "subf"; "hp"] 1 (MAP_EVERY EXISTS_TAC [parse_term "p:form"; parse_term "M:form list"]),7,6,5,4,11,10,9,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "boxq"; "w"; "subf"; "hp"] 1 (MATCH_MP_TAC ACCESSIBILITY_LEMMA),7,6,5,4,11,10,9,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "boxq"; "w"; "subf"] 2 (EQ_TAC),7,6,5,4,11,10,9,13,14;
      !(q:form) (w:(form)list).
          Box (q:form) SUBFORMULA (p:form) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
          ==> (MEM:form->(form)list->bool) (Box (q:form))
              (w:(form)list) =
              (!(x:(form)list).
                   (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w:(form)list)
                   (x:(form)list)
                   ==> (MEM:form->(form)list->bool) (q:form)
                       (x:(form)list)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (INTRO_TAC "!q w; boxq w subf"),7,6,5,4,8;
      !(a:(char)list) (w:(form)list).
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
          ==> ((Atom:(char)list->form) (a:(char)list) SUBFORMULA
               (p:form) /\
               (MEM:form->(form)list->bool)
               ((Atom:(char)list->form) (a:(char)list))
               (w:(form)list)) =
              ((MEM:form->(form)list->bool)
               ((Atom:(char)list->form) (a:(char)list))
               (w:(form)list) /\
               (Atom:(char)list->form) (a:(char)list) SUBFORMULA
               (p:form)) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),7,6,5,4;
      (!(q:form) (w:(form)list).
           Box (q:form) SUBFORMULA (p:form) /\
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (w:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))
           ==> (MEM:form->(form)list->bool) (Box (q:form))
               (w:(form)list) =
               (!(x:(form)list).
                    (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                    (p:form)
                    (w:(form)list)
                    (x:(form)list)
                    ==> (MEM:form->(form)list->bool) (q:form)
                        (x:(form)list))) /\
      (!(a:(char)list) (w:(form)list).
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (w:(form)list)
                ==> (q:form) SUBSENTENCE (p:form))
           ==> ((Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (MEM:form->(form)list->bool)
                ((Atom:(char)list->form) (a:(char)list))
                (w:(form)list)) =
               ((MEM:form->(form)list->bool)
                ((Atom:(char)list->form) (a:(char)list))
                (w:(form)list) /\
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,18,19;
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(q :form).
          (((!) :((form)list->bool)->bool)
           (\(w :(form)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  (((Box) :form->form) (q :form))) (p :form)))
               ((((IN) :(form)list->((form)list->bool)->bool)
                 (w :(form)list))
                ((GSPEC :((form)list->bool)->(form)list->bool)
                 (\(v :(form)list).
                  (((?) :((form)list->bool)->bool)
                   (\(M :(form)list).
                    ((((SETSPEC :(form)list->bool->(form)list->bool)
                       (v :(form)list))
                      ((((/\) :bool->bool->bool)
                        (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                          (p :form)) (M :(form)list)))
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (M :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))) (M :(form)list)))))))))
             ((((=) :bool->bool->bool)
               (((MEM :form->(form)list->bool)
                 (((Box) :form->form) (q :form))) (w :(form)list)))
              (((!) :((form)list->bool)->bool)
               (\(x :(form)list).
                ((((==>) :bool->bool->bool)
                  ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                     (p :form)) (w :(form)list)) (x :(form)list)))
                 (((MEM :form->(form)list->bool) (q :form))
                  (x :(form)list))))))))))))
       (((!) :((char)list->bool)->bool)
        (\(a :(char)list).
         (((!) :((form)list->bool)->bool)
          (\(w :(form)list).
           ((((==>) :bool->bool->bool)
             ((((IN) :(form)list->((form)list->bool)->bool)
               (w :(form)list))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list))))))))
            ((((=) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (p :form)))
               (((MEM :form->(form)list->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w :(form)list))))
             ((((/\) :bool->bool->bool)
               (((MEM :form->(form)list->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w :(form)list)))
              ((((SUBFORMULA) :form->form->bool)
                ((Atom :(char)list->form) (a :(char)list))) (p :form)))))))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),7,6,5,4,20;
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((ITF :((form)list->bool)#((form)list->(form)list->bool)->bool)
           ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
             ((GSPEC :((form)list->bool)->(form)list->bool)
              (\(v :(form)list).
               (((?) :((form)list->bool)->bool)
                (\(M :(form)list).
                 ((((SETSPEC :(form)list->bool->(form)list->bool)
                    (v :(form)list))
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (M :(form)list)))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((==>) :bool->bool->bool)
                        (((MEM :form->(form)list->bool) (q :form))
                         (M :(form)list)))
                       ((((SUBSENTENCE) :form->form->bool) (q :form))
                        (p :form))))))) (M :(form)list)))))))
            ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
             (p :form)))))
         (((!) :(form->bool)->bool)
          (\(q :form).
           (((!) :((form)list->bool)->bool)
            (\(w :(form)list).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((SUBFORMULA) :form->form->bool)
                   (((Box) :form->form) (q :form))) (p :form)))
                ((((IN) :(form)list->((form)list->bool)->bool)
                  (w :(form)list))
                 ((GSPEC :((form)list->bool)->(form)list->bool)
                  (\(v :(form)list).
                   (((?) :((form)list->bool)->bool)
                    (\(M :(form)list).
                     ((((SETSPEC :(form)list->bool->(form)list->bool)
                        (v :(form)list))
                       ((((/\) :bool->bool->bool)
                         (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                           (p :form)) (M :(form)list)))
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((((==>) :bool->bool->bool)
                            (((MEM :form->(form)list->bool) (q :form))
                             (M :(form)list)))
                           ((((SUBSENTENCE) :form->form->bool)
                             (q :form)) (p :form)))))))
                      (M :(form)list)))))))))
              ((((=) :bool->bool->bool)
                (((MEM :form->(form)list->bool)
                  (((Box) :form->form) (q :form))) (w :(form)list)))
               (((!) :((form)list->bool)->bool)
                (\(x :(form)list).
                 ((((==>) :bool->bool->bool)
                   ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                      (p :form)) (w :(form)list)) (x :(form)list)))
                  (((MEM :form->(form)list->bool) (q :form))
                   (x :(form)list)))))))))))))
       (((!) :((char)list->bool)->bool)
        (\(a :(char)list).
         (((!) :((form)list->bool)->bool)
          (\(w :(form)list).
           ((((==>) :bool->bool->bool)
             ((((IN) :(form)list->((form)list->bool)->bool)
               (w :(form)list))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list))))))))
            ((((=) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (p :form)))
               (((MEM :form->(form)list->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w :(form)list))))
             ((((/\) :bool->bool->bool)
               (((MEM :form->(form)list->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w :(form)list)))
              ((((SUBFORMULA) :form->form->bool)
                ((Atom :(char)list->form) (a :(char)list))) (p :form)))))))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ITF_MAXIMAL_CONSISTENT]),7,6,5,4,21;
      ~(|-- :form->bool) (p:form) /\
      (GL_STANDARD_MODEL:form->((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->bool)
      (p:form)
      ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                         (p:form)
                         (M:(form)list) /\
                         (!(q:form).
                              (MEM:form->(form)list->bool) (q:form)
                              (M:(form)list)
                              ==> (q:form) SUBSENTENCE (p:form))},
       (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
      (\(a:(char)list) (w:(form)list).
           (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
           (MEM:form->(form)list->bool)
           ((Atom:(char)list->form) (a:(char)list))
           (w:(form)list)) /\
      (p:form) SUBFORMULA (p:form) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBFORMULA_REFL; GL_STANDARD_MODEL; GL_STANDARD_FRAME]),7,6,5,4,22;
      (M:(form)list) IN
      {(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))} [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM]),7,6,5,4;
      ~(MEM:form->(form)list->bool) (p:form) (M:(form)list) [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MAXIMAL_CONSISTENT; CONSISTENT_NC]),7,6,5,4;
      ((((==>) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          (((MEM :form->(form)list->bool) (p :form)) (M :(form)list)))
         (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
             ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
               ((GSPEC :((form)list->bool)->(form)list->bool)
                (\(v :(form)list).
                 (((?) :((form)list->bool)->bool)
                  (\(M :(form)list).
                   ((((SETSPEC :(form)list->bool->(form)list->bool)
                      (v :(form)list))
                     ((((/\) :bool->bool->bool)
                       (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                         (p :form)) (M :(form)list)))
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (M :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))) (M :(form)list)))))))
              ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
               (p :form))))
            (\(a :(char)list).
             (\(w :(form)list).
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (p :form)))
               (((MEM :form->(form)list->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w :(form)list)))))) (p :form)) (M :(form)list))))
       (((~) :bool->bool)
        (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
            ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list)))))))
             ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form))))
           (\(a :(char)list).
            (\(w :(form)list).
             ((((/\) :bool->bool->bool)
               ((((SUBFORMULA) :form->form->bool)
                 ((Atom :(char)list->form) (a :(char)list))) (p :form)))
              (((MEM :form->(form)list->bool)
                ((Atom :(char)list->form) (a :(char)list)))
               (w :(form)list)))))) (p :form)) (M :(form)list)))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC GSYM)),7,6,5,4,25;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((IN) :(form)list->((form)list->bool)->bool)
            (M :(form)list))
           ((GSPEC :((form)list->bool)->(form)list->bool)
            (\(v :(form)list).
             (((?) :((form)list->bool)->bool)
              (\(M :(form)list).
               ((((SETSPEC :(form)list->bool->(form)list->bool)
                  (v :(form)list))
                 ((((/\) :bool->bool->bool)
                   (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                     (p :form)) (M :(form)list)))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((==>) :bool->bool->bool)
                      (((MEM :form->(form)list->bool) (q :form))
                       (M :(form)list)))
                     ((((SUBSENTENCE) :form->form->bool) (q :form))
                      (p :form))))))) (M :(form)list))))))))
         ((((=) :bool->bool->bool)
           (((MEM :form->(form)list->bool) (p :form)) (M :(form)list)))
          (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
              ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
                ((GSPEC :((form)list->bool)->(form)list->bool)
                 (\(v :(form)list).
                  (((?) :((form)list->bool)->bool)
                   (\(M :(form)list).
                    ((((SETSPEC :(form)list->bool->(form)list->bool)
                       (v :(form)list))
                      ((((/\) :bool->bool->bool)
                        (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                          (p :form)) (M :(form)list)))
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (M :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))) (M :(form)list)))))))
               ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                (p :form))))
             (\(a :(char)list).
              (\(w :(form)list).
               ((((/\) :bool->bool->bool)
                 ((((SUBFORMULA) :form->form->bool)
                   ((Atom :(char)list->form) (a :(char)list)))
                  (p :form)))
                (((MEM :form->(form)list->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (w :(form)list)))))) (p :form)) (M :(form)list)))))
       (((~) :bool->bool)
        (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
            ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list)))))))
             ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form))))
           (\(a :(char)list).
            (\(w :(form)list).
             ((((/\) :bool->bool->bool)
               ((((SUBFORMULA) :form->form->bool)
                 ((Atom :(char)list->form) (a :(char)list))) (p :form)))
              (((MEM :form->(form)list->bool)
                ((Atom :(char)list->form) (a :(char)list)))
               (w :(form)list)))))) (p :form)) (M :(form)list)))) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,24,26;
      ((((==>) :bool->bool->bool)
        (((!) :((form)list->bool)->bool)
         (\(w :(form)list).
          ((((==>) :bool->bool->bool)
            ((((IN) :(form)list->((form)list->bool)->bool)
              (w :(form)list))
             ((GSPEC :((form)list->bool)->(form)list->bool)
              (\(v :(form)list).
               (((?) :((form)list->bool)->bool)
                (\(M :(form)list).
                 ((((SETSPEC :(form)list->bool->(form)list->bool)
                    (v :(form)list))
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (M :(form)list)))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((==>) :bool->bool->bool)
                        (((MEM :form->(form)list->bool) (q :form))
                         (M :(form)list)))
                       ((((SUBSENTENCE) :form->form->bool) (q :form))
                        (p :form))))))) (M :(form)list))))))))
           ((((=) :bool->bool->bool)
             (((MEM :form->(form)list->bool) (p :form))
              (w :(form)list)))
            (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
                ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
                  ((GSPEC :((form)list->bool)->(form)list->bool)
                   (\(v :(form)list).
                    (((?) :((form)list->bool)->bool)
                     (\(M :(form)list).
                      ((((SETSPEC :(form)list->bool->(form)list->bool)
                         (v :(form)list))
                        ((((/\) :bool->bool->bool)
                          (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                            (p :form)) (M :(form)list)))
                         (((!) :(form->bool)->bool)
                          (\(q :form).
                           ((((==>) :bool->bool->bool)
                             (((MEM :form->(form)list->bool) (q :form))
                              (M :(form)list)))
                            ((((SUBSENTENCE) :form->form->bool)
                              (q :form)) (p :form)))))))
                       (M :(form)list)))))))
                 ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                  (p :form))))
               (\(a :(char)list).
                (\(w :(form)list).
                 ((((/\) :bool->bool->bool)
                   ((((SUBFORMULA) :form->form->bool)
                     ((Atom :(char)list->form) (a :(char)list)))
                    (p :form)))
                  (((MEM :form->(form)list->bool)
                    ((Atom :(char)list->form) (a :(char)list)))
                   (w :(form)list)))))) (p :form)) (w :(form)list)))))))
       (((~) :bool->bool)
        (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
            ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list)))))))
             ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form))))
           (\(a :(char)list).
            (\(w :(form)list).
             ((((/\) :bool->bool->bool)
               ((((SUBFORMULA) :form->form->bool)
                 ((Atom :(char)list->form) (a :(char)list))) (p :form)))
              (((MEM :form->(form)list->bool)
                ((Atom :(char)list->form) (a :(char)list)))
               (w :(form)list)))))) (p :form)) (M :(form)list)))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "M:form list")))),7,6,5,4,27;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool) ((|-- :form->bool) (p :form))))
           ((((/\) :bool->bool->bool)
             ((((GL_STANDARD_MODEL :form->((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->bool)
                (p :form))
               ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
                 ((GSPEC :((form)list->bool)->(form)list->bool)
                  (\(v :(form)list).
                   (((?) :((form)list->bool)->bool)
                    (\(M :(form)list).
                     ((((SETSPEC :(form)list->bool->(form)list->bool)
                        (v :(form)list))
                       ((((/\) :bool->bool->bool)
                         (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                           (p :form)) (M :(form)list)))
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((((==>) :bool->bool->bool)
                            (((MEM :form->(form)list->bool) (q :form))
                             (M :(form)list)))
                           ((((SUBSENTENCE) :form->form->bool)
                             (q :form)) (p :form)))))))
                      (M :(form)list)))))))
                ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                 (p :form))))
              (\(a :(char)list).
               (\(w :(form)list).
                ((((/\) :bool->bool->bool)
                  ((((SUBFORMULA) :form->form->bool)
                    ((Atom :(char)list->form) (a :(char)list)))
                   (p :form)))
                 (((MEM :form->(form)list->bool)
                   ((Atom :(char)list->form) (a :(char)list)))
                  (w :(form)list)))))))
            ((((SUBFORMULA) :form->form->bool) (p :form)) (p :form)))))
         (((!) :((form)list->bool)->bool)
          (\(w :(form)list).
           ((((==>) :bool->bool->bool)
             ((((IN) :(form)list->((form)list->bool)->bool)
               (w :(form)list))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list))))))))
            ((((=) :bool->bool->bool)
              (((MEM :form->(form)list->bool) (p :form))
               (w :(form)list)))
             (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
                 ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
                   ((GSPEC :((form)list->bool)->(form)list->bool)
                    (\(v :(form)list).
                     (((?) :((form)list->bool)->bool)
                      (\(M :(form)list).
                       ((((SETSPEC :(form)list->bool->(form)list->bool)
                          (v :(form)list))
                         ((((/\) :bool->bool->bool)
                           (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                             (p :form)) (M :(form)list)))
                          (((!) :(form->bool)->bool)
                           (\(q :form).
                            ((((==>) :bool->bool->bool)
                              (((MEM :form->(form)list->bool)
                                (q :form)) (M :(form)list)))
                             ((((SUBSENTENCE) :form->form->bool)
                               (q :form)) (p :form)))))))
                        (M :(form)list)))))))
                  ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form))))
                (\(a :(char)list).
                 (\(w :(form)list).
                  ((((/\) :bool->bool->bool)
                    ((((SUBFORMULA) :form->form->bool)
                      ((Atom :(char)list->form) (a :(char)list)))
                     (p :form)))
                   (((MEM :form->(form)list->bool)
                     ((Atom :(char)list->form) (a :(char)list)))
                    (w :(form)list)))))) (p :form)) (w :(form)list))))))))
       (((~) :bool->bool)
        (((((holds :((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
            ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
              ((GSPEC :((form)list->bool)->(form)list->bool)
               (\(v :(form)list).
                (((?) :((form)list->bool)->bool)
                 (\(M :(form)list).
                  ((((SETSPEC :(form)list->bool->(form)list->bool)
                     (v :(form)list))
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (M :(form)list)))
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((==>) :bool->bool->bool)
                         (((MEM :form->(form)list->bool) (q :form))
                          (M :(form)list)))
                        ((((SUBSENTENCE) :form->form->bool) (q :form))
                         (p :form))))))) (M :(form)list)))))))
             ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
              (p :form))))
           (\(a :(char)list).
            (\(w :(form)list).
             ((((/\) :bool->bool->bool)
               ((((SUBFORMULA) :form->form->bool)
                 ((Atom :(char)list->form) (a :(char)list))) (p :form)))
              (((MEM :form->(form)list->bool)
                ((Atom :(char)list->form) (a :(char)list)))
               (w :(form)list)))))) (p :form)) (M :(form)list)))) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,23,28;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "{M | MAXIMAL_CONSISTENT p M /\\ (!q. MEM q M ==> q SUBSENTENCE p)}";
     parse_term "GL_STANDARD_REL p";
     parse_term "p:form";
     parse_term "\\a w. Atom a SUBFORMULA p /\\ MEM (Atom a) w";
     parse_term "p:form"] GL_truth_lemma)),7,6,5,4,29;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_COUNTERMODEL_ALT = Miz3_inline.prove
 (`!p. ~(|-- p)
       ==>
       ~holds_in
          ({M | MAXIMAL_CONSISTENT p M /\ (!q. MEM q M ==> q SUBSENTENCE p)},
           GL_STANDARD_REL p)
          p`,
  ("@binding:GL/completeness.ml:815:4:GL_COUNTERMODEL_ALT:0", {miz|!(p:form).
    ~(|-- :form->bool) (p:form)
    ==> ~(holds_in:((form)list->bool)#((form)list->(form)list->bool)->form->bool)
         ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                            (p:form)
                            (M:(form)list) /\
                            (!(q:form).
                                 (MEM:form->(form)list->bool) (q:form)
                                 (M:(form)list)
                                 ==> (q:form) SUBSENTENCE (p:form))},
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
         (p:form) [1]
proof
  let p be form;
  assume ~(|-- :form->bool) (p:form) [2];
  !(M:(form)list).
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list)
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (M:(form)list)
      ==> (?(w:(form)list).
               ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                (w:(form)list) /\
                (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (w:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form))) /\
               ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
                ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                                   (p:form)
                                   (M:(form)list) /\
                                   (!(q:form).
                                        (MEM:form->(form)list->bool)
                                        (q:form)
                                        (M:(form)list)
                                        ==> (q:form) SUBSENTENCE
                                            (p:form))},
                 (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                 (p:form))
                (\(a:(char)list) (w:(form)list).
                     (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                     (p:form) /\
                     (MEM:form->(form)list->bool)
                     ((Atom:(char)list->form) (a:(char)list))
                     (w:(form)list))
                (p:form)
                (w:(form)list)) [3]
  proof
    let M be (form)list;
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [4];
    assume (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [5];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) [6];
    ~(|-- :form->bool) (p:form) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (M:(form)list) /\
    (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (M:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) [7]
      by MIZ3_HOL_CONTEXT ["p"; "max"; "mem"; "subf"] (ASM_REWRITE_TAC []),2,6,5,4;
    ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
     ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))},
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
     (\(a:(char)list) (w:(form)list).
          (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
          (MEM:form->(form)list->bool)
          ((Atom:(char)list->form) (a:(char)list))
          (w:(form)list))
     (p:form)
     (M:(form)list) [8]
      by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (MATCH_MP_TAC GL_COUNTERMODEL),2,6,5,4,7;
    ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
     (M:(form)list) /\
     (!(q:form).
          (MEM:form->(form)list->bool) (q:form) (M:(form)list)
          ==> (q:form) SUBSENTENCE (p:form))) /\
    ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
     ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))},
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
     (\(a:(char)list) (w:(form)list).
          (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
          (MEM:form->(form)list->bool)
          ((Atom:(char)list->form) (a:(char)list))
          (w:(form)list))
     (p:form)
     (M:(form)list) [9]
      by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (ASM_REWRITE_TAC []),2,6,5,4,8;
  qed
    by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (EXISTS_TAC (parse_term "M:form list")),2,6,5,4,9;
  ?(w:(form)list).
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (w:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (w:(form)list)
            ==> (q:form) SUBSENTENCE (p:form))) /\
      ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
       ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                          (p:form)
                          (M:(form)list) /\
                          (!(q:form).
                               (MEM:form->(form)list->bool) (q:form)
                               (M:(form)list)
                               ==> (q:form) SUBSENTENCE (p:form))},
        (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
       (\(a:(char)list) (w:(form)list).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (MEM:form->(form)list->bool)
            ((Atom:(char)list->form) (a:(char)list))
            (w:(form)list))
       (p:form)
       (w:(form)list) [10]
    by MIZ3_HOL_BRANCHES ["p"] 1 (DESTRUCT_TAC "@M. max mem subf"
  (MATCH_MP NONEMPTY_MAXIMAL_CONSISTENT (ASSUME (parse_term "~ |-- p")))),2,3;
  ?(V:(char)list->(form)list->bool) (w:(form)list).
      ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
       (w:(form)list) /\
       (!(q:form).
            (MEM:form->(form)list->bool) (q:form) (w:(form)list)
            ==> (q:form) SUBSENTENCE (p:form))) /\
      ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
       ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                          (p:form)
                          (M:(form)list) /\
                          (!(q:form).
                               (MEM:form->(form)list->bool) (q:form)
                               (M:(form)list)
                               ==> (q:form) SUBSENTENCE (p:form))},
        (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
       (V:(char)list->(form)list->bool)
       (p:form)
       (w:(form)list) [11]
    by MIZ3_HOL_BRANCHES ["p"] 1 (EXISTS_TAC (parse_term "\\a w. Atom a SUBFORMULA p /\\ MEM (Atom a) w")),2,10;
qed
  by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [holds_in; NOT_FORALL_THM; NOT_IMP; IN_ELIM_THM]),2,11;
|miz}));;

let COMPLETENESS_THEOREM = Miz3_inline.prove
 (`!p. ITF:(form list->bool)#(form list->form list->bool)->bool |= p
       ==> |-- p`,
  ("@binding:GL/completeness.ml:830:4:COMPLETENESS_THEOREM:0", {miz|!(p:form).
    (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool) |=
    (p:form)
    ==> (|-- :form->bool) (p:form) [1]
proof
  let p be form;
  ~(|-- :form->bool) (p:form)
  ==> ~((ITF:((form)list->bool)#((form)list->(form)list->bool)->bool) |=
        (p:form)) [2]
  proof
    assume ~(|-- :form->bool) (p:form) [3];
    (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
    ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                       (p:form)
                       (M:(form)list) /\
                       (!(q:form).
                            (MEM:form->(form)list->bool) (q:form)
                            (M:(form)list)
                            ==> (q:form) SUBSENTENCE (p:form))},
     (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)) [4]
      by MIZ3_HOL_BRANCHES ["p"] 1 (MATCH_MP_TAC ITF_MAXIMAL_CONSISTENT),3,3;
    ~(holds_in:((form)list->bool)#((form)list->(form)list->bool)->form->bool)
     ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))},
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
     (p:form) [5]
      by MIZ3_HOL_BRANCHES ["p"] 1 (MATCH_MP_TAC GL_COUNTERMODEL_ALT),3,3;
    ((((/\) :bool->bool->bool)
    ((ITF :((form)list->bool)#((form)list->(form)list->bool)->bool)
    ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
    ((GSPEC :((form)list->bool)->(form)list->bool)
    (\(v :(form)list).
    (((?) :((form)list->bool)->bool)
    (\(M :(form)list).
    ((((SETSPEC :(form)list->bool->(form)list->bool) (v :(form)list))
     ((((/\) :bool->bool->bool)
       (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
        (M :(form)list)))
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          (((MEM :form->(form)list->bool) (q :form)) (M :(form)list)))
         ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))))))
    (M :(form)list)))))))
    ((GL_STANDARD_REL :form->(form)list->(form)list->bool) (p :form)))))
    (((~) :bool->bool)
    (((holds_in :((form)list->bool)#((form)list->(form)list->bool)->form->bool)
    ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
    ((GSPEC :((form)list->bool)->(form)list->bool)
    (\(v :(form)list).
    (((?) :((form)list->bool)->bool)
    (\(M :(form)list).
    ((((SETSPEC :(form)list->bool->(form)list->bool) (v :(form)list))
      ((((/\) :bool->bool->bool)
        (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
         (M :(form)list)))
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((==>) :bool->bool->bool)
           (((MEM :form->(form)list->bool) (q :form)) (M :(form)list)))
          ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))))))
     (M :(form)list)))))))
    ((GL_STANDARD_REL :form->(form)list->(form)list->bool) (p :form))))
    (p :form)))) [6] by MIZ3_HOL_BRANCHES ["p"] 2 (CONJ_TAC),3,4,5;
    (((~) :bool->bool)
     ((((==>) :bool->bool->bool)
       ((ITF :((form)list->bool)#((form)list->(form)list->bool)->bool)
        ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list)))))))
         ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
          (p :form)))))
      (((holds_in :((form)list->bool)#((form)list->(form)list->bool)->form->bool)
        ((((,) :((form)list->bool)->((form)list->(form)list->bool)->((form)list->bool)#((form)list->(form)list->bool))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list)))))))
         ((GL_STANDARD_REL :form->(form)list->(form)list->bool)
          (p :form)))) (p :form)))) [7]
      by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [NOT_IMP]),3,6;
    ?(f:((form)list->bool)#((form)list->(form)list->bool)).
        ~((ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
          (f:((form)list->bool)#((form)list->(form)list->bool))
          ==> (holds_in:((form)list->bool)#((form)list->(form)list->bool)->form->bool)
              (f:((form)list->bool)#((form)list->(form)list->bool))
              (p:form)) [8]
      by MIZ3_HOL_BRANCHES ["p"] 1 (EXISTS_TAC
  (parse_term
     "({M | MAXIMAL_CONSISTENT p M /\\\n                    (!q. MEM q M ==> q SUBSENTENCE p)},\n               GL_STANDARD_REL p)")),3,7;
  qed
    by MIZ3_HOL_BRANCHES ["p"] 1 (REWRITE_TAC [valid; NOT_FORALL_THM]),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Modal completeness for GL for models on a generic (infinite) domain.      *)
(* ------------------------------------------------------------------------- *)

let COMPLETENESS_THEOREM_GEN = Miz3_inline.prove
 (`!p. INFINITE (:A) /\ ITF:(A->bool)#(A->A->bool)->bool |= p ==> |-- p`,
  ("@binding:GL/completeness.ml:846:4:COMPLETENESS_THEOREM_GEN:0", {miz|!(p:form).
    (INFINITE:(A->bool)->bool) (:A) /\
    (ITF:(A->bool)#(A->A->bool)->bool) |= (p:form)
    ==> (|-- :form->bool) (p:form) [1]
proof
  (INFINITE:(A->bool)->bool) (:A)
  ==> (!(p:form).
           (ITF:(A->bool)#(A->A->bool)->bool) |= (p:form)
           ==> (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool) |=
               (p:form)) [2]
  proof
    assume (INFINITE:(A->bool)->bool) (:A) [3];
    !(W1:(form)list->bool) (R1:(form)list->(form)list->bool) 
        (V1:(char)list->(form)list->bool) (w1:(form)list).
        (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
        ((W1:(form)list->bool),(R1:(form)list->(form)list->bool)) /\
        (w1:(form)list) IN (W1:(form)list->bool)
        ==> (?(W2:A->bool) (R2:A->A->bool) (V2:(char)list->A->bool) 
                 (w2:A).
                 (ITF:(A->bool)#(A->A->bool)->bool)
                 ((W2:A->bool),(R2:A->A->bool)) /\
                 (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
                 ((W1:(form)list->bool),
                  (R1:(form)list->(form)list->bool),
                  (V1:(char)list->(form)list->bool))
                 ((W2:A->bool),
                  (R2:A->A->bool),
                  (V2:(char)list->A->bool))
                 (w1:(form)list)
                 (w2:A)) [4]
    proof
      let W1 be (form)list->bool;
      let R1 be (form)list->(form)list->bool;
      let V1 be (char)list->(form)list->bool;
      let w1 be (form)list;
      (w1:(form)list) IN (W1:(form)list->bool)
      ==> (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
          ((W1:(form)list->bool),(R1:(form)list->(form)list->bool))
      ==> (?(W2:A->bool) (R2:A->A->bool) (V2:(char)list->A->bool) 
               (w2:A).
               (ITF:(A->bool)#(A->A->bool)->bool)
               ((W2:A->bool),(R2:A->A->bool)) /\
               (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
               ((W1:(form)list->bool),
                (R1:(form)list->(form)list->bool),
                (V1:(char)list->(form)list->bool))
               ((W2:A->bool),(R2:A->A->bool),(V2:(char)list->A->bool))
               (w1:(form)list)
               (w2:A)) [5]
      proof
        assume (w1:(form)list) IN (W1:(form)list->bool) [6];
        assume (ITF:((form)list->bool)#((form)list->(form)list->bool)->bool)
               ((W1:(form)list->bool),
                (R1:(form)list->(form)list->bool)) [7];
        (COUNTABLE:((form)list->bool)->bool) (:(form)list) [8]
          by MIZ3_HOL_CONTEXT ["A"; "itf1"; "w1"] (ASM_SIMP_TAC [COUNTABLE_LIST; COUNTABLE_FORM]),3,7,6;
        (:(form)list) <=_c (:num) /\ (:num) <=_c (:A) [9]
          by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"] 1 (ASM_REWRITE_TAC [GSYM INFINITE_CARD_LE; GSYM COUNTABLE_ALT]),3,7,6,8;
        (:(form)list) <=_c (:A) [10]
          by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:num)")),3,7,6,9;
        (:(form)list) <=_c (:A)
        ==> (?(f:(form)list->A).
                 !(x:(form)list) (y:(form)list).
                     (f:(form)list->A) (x:(form)list) =
                     (f:(form)list->A) (y:(form)list)
                     ==> (x:(form)list) = (y:(form)list)) [11]
          by MIZ3_HOL_CONTEXT ["A"; "itf1"; "w1"] (REWRITE_TAC [le_c; IN_UNIV]),3,7,6;
        ?(f:(form)list->A).
            !(x:(form)list) (y:(form)list).
                (f:(form)list->A) (x:(form)list) =
                (f:(form)list->A) (y:(form)list)
                ==> (x:(form)list) = (y:(form)list) [12]
          by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"] 2 (SUBGOAL_THEN (parse_term "(:form list) <=_c (:A)") MP_TAC),3,7,6,10,11;
        !(f:(form)list->A).
            (!(x:(form)list) (y:(form)list).
                 (f:(form)list->A) (x:(form)list) =
                 (f:(form)list->A) (y:(form)list)
                 ==> (x:(form)list) = (y:(form)list))
            ==> (?(W2:A->bool) (R2:A->A->bool) (V2:(char)list->A->bool) 
                     (w2:A).
                     (ITF:(A->bool)#(A->A->bool)->bool)
                     ((W2:A->bool),(R2:A->A->bool)) /\
                     (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
                     ((W1:(form)list->bool),
                      (R1:(form)list->(form)list->bool),
                      (V1:(char)list->(form)list->bool))
                     ((W2:A->bool),
                      (R2:A->A->bool),
                      (V2:(char)list->A->bool))
                     (w1:(form)list)
                     (w2:A)) [13]
        proof
          let f be (form)list->A;
          assume !(x:(form)list) (y:(form)list).
                     (f:(form)list->A) (x:(form)list) =
                     (f:(form)list->A) (y:(form)list)
                     ==> (x:(form)list) = (y:(form)list) [14];
          ~((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
            (f:(form)list->A)
            (W1:(form)list->bool) =
            {}) [15]
            by MIZ3_HOL_CONTEXT ["A"; "itf1"; "w1"; "inj"] (HYP SET_TAC "w1" []),3,7,6,14;
          !(x:A) (y:A).
              (?(a:(form)list) (b:(form)list).
                   (a:(form)list) IN (W1:(form)list->bool) /\
                   (b:(form)list) IN (W1:(form)list->bool) /\
                   (x:A) = (f:(form)list->A) (a:(form)list) /\
                   (y:A) = (f:(form)list->A) (b:(form)list) /\
                   (R1:(form)list->(form)list->bool) (a:(form)list)
                   (b:(form)list))
              ==> (x:A) IN
                  (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                  (f:(form)list->A)
                  (W1:(form)list->bool) /\
                  (y:A) IN
                  (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                  (f:(form)list->A)
                  (W1:(form)list->bool) [16]
            by MIZ3_HOL_CONTEXT ["A"; "itf1"; "w1"; "inj"] (SET_TAC []),3,7,6,14;
          (FINITE:(A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
          (W1:(form)list->bool)) [17]
            by MIZ3_HOL_CONTEXT ["A"; "itf1"; "w1"; "inj"] (ASM_MESON_TAC [ITF; FINITE_IMAGE]),3,7,6,14;
          (!(x:(form)list).
               (x:(form)list) IN (W1:(form)list->bool)
               ==> ~(R1:(form)list->(form)list->bool) (x:(form)list)
                    (x:(form)list))
          ==> (!(x:(form)list).
                   (x:(form)list) IN (W1:(form)list->bool)
                   ==> ~(?(a:(form)list) (b:(form)list).
                             (a:(form)list) IN (W1:(form)list->bool) /\
                             (b:(form)list) IN (W1:(form)list->bool) /\
                             (f:(form)list->A) (x:(form)list) =
                             (f:(form)list->A) (a:(form)list) /\
                             (f:(form)list->A) (x:(form)list) =
                             (f:(form)list->A) (b:(form)list) /\
                             (R1:(form)list->(form)list->bool)
                             (a:(form)list)
                             (b:(form)list))) [18]
          proof
            assume !(x:(form)list).
                       (x:(form)list) IN (W1:(form)list->bool)
                       ==> ~(R1:(form)list->(form)list->bool)
                            (x:(form)list)
                            (x:(form)list) [19];
          qed
            by MIZ3_HOL_CONTEXT ["A"; "w1"; "inj"; "irrefl"] (HYP MESON_TAC " irrefl inj" []),3,6,14,19;
          !(x:(form)list).
              (x:(form)list) IN (W1:(form)list->bool)
              ==> ~(?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (f:(form)list->A) (x:(form)list) =
                        (f:(form)list->A) (a:(form)list) /\
                        (f:(form)list->A) (x:(form)list) =
                        (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list)) [20]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (HYP_TAC "itf1: _ _ _ irrefl _" (REWRITE_RULE [ITF])),3,7,6,14,18;
          !(x:A).
              (x:A) IN
              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
              (f:(form)list->A)
              (W1:(form)list->bool)
              ==> ~(?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (x:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list)) [21]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),3,7,6,14,20;
          (!(x:(form)list) (y:(form)list) (z:(form)list).
               (x:(form)list) IN (W1:(form)list->bool) /\
               (y:(form)list) IN (W1:(form)list->bool) /\
               (z:(form)list) IN (W1:(form)list->bool) /\
               (R1:(form)list->(form)list->bool) (x:(form)list)
               (y:(form)list) /\
               (R1:(form)list->(form)list->bool) (y:(form)list)
               (z:(form)list)
               ==> (R1:(form)list->(form)list->bool) (x:(form)list)
                   (z:(form)list))
          ==> (!(x:(form)list).
                   (x:(form)list) IN (W1:(form)list->bool)
                   ==> (!(x':(form)list).
                            (x':(form)list) IN (W1:(form)list->bool)
                            ==> (!(x'':(form)list).
                                     (x'':(form)list) IN
                                     (W1:(form)list->bool)
                                     ==> (?(a:(form)list) 
                                              (b:(form)list).
                                              (a:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (b:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (f:(form)list->A)
                                              (x:(form)list) =
                                              (f:(form)list->A)
                                              (a:(form)list) /\
                                              (f:(form)list->A)
                                              (x':(form)list) =
                                              (f:(form)list->A)
                                              (b:(form)list) /\
                                              (R1:(form)list->(form)list->bool)
                                              (a:(form)list)
                                              (b:(form)list))
                                     ==> (?(a:(form)list) 
                                              (b:(form)list).
                                              (a:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (b:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (f:(form)list->A)
                                              (x':(form)list) =
                                              (f:(form)list->A)
                                              (a:(form)list) /\
                                              (f:(form)list->A)
                                              (x'':(form)list) =
                                              (f:(form)list->A)
                                              (b:(form)list) /\
                                              (R1:(form)list->(form)list->bool)
                                              (a:(form)list)
                                              (b:(form)list))
                                     ==> (?(a:(form)list) 
                                              (b:(form)list).
                                              (a:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (b:(form)list) IN
                                              (W1:(form)list->bool) /\
                                              (f:(form)list->A)
                                              (x:(form)list) =
                                              (f:(form)list->A)
                                              (a:(form)list) /\
                                              (f:(form)list->A)
                                              (x'':(form)list) =
                                              (f:(form)list->A)
                                              (b:(form)list) /\
                                              (R1:(form)list->(form)list->bool)
                                              (a:(form)list)
                                              (b:(form)list))))) [22]
          proof
            assume !(x:(form)list) (y:(form)list) (z:(form)list).
                       (x:(form)list) IN (W1:(form)list->bool) /\
                       (y:(form)list) IN (W1:(form)list->bool) /\
                       (z:(form)list) IN (W1:(form)list->bool) /\
                       (R1:(form)list->(form)list->bool) (x:(form)list)
                       (y:(form)list) /\
                       (R1:(form)list->(form)list->bool) (y:(form)list)
                       (z:(form)list)
                       ==> (R1:(form)list->(form)list->bool)
                           (x:(form)list)
                           (z:(form)list) [23];
          qed
            by MIZ3_HOL_CONTEXT ["A"; "w1"; "inj"; "trans"] (HYP MESON_TAC " trans inj" []),3,6,14,23;
          !(x:(form)list).
              (x:(form)list) IN (W1:(form)list->bool)
              ==> (!(x':(form)list).
                       (x':(form)list) IN (W1:(form)list->bool)
                       ==> (!(x'':(form)list).
                                (x'':(form)list) IN
                                (W1:(form)list->bool)
                                ==> (?(a:(form)list) 
                                         (b:(form)list).
                                         (a:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (b:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (f:(form)list->A)
                                         (x:(form)list) =
                                         (f:(form)list->A)
                                         (a:(form)list) /\
                                         (f:(form)list->A)
                                         (x':(form)list) =
                                         (f:(form)list->A)
                                         (b:(form)list) /\
                                         (R1:(form)list->(form)list->bool)
                                         (a:(form)list)
                                         (b:(form)list))
                                ==> (?(a:(form)list) 
                                         (b:(form)list).
                                         (a:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (b:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (f:(form)list->A)
                                         (x':(form)list) =
                                         (f:(form)list->A)
                                         (a:(form)list) /\
                                         (f:(form)list->A)
                                         (x'':(form)list) =
                                         (f:(form)list->A)
                                         (b:(form)list) /\
                                         (R1:(form)list->(form)list->bool)
                                         (a:(form)list)
                                         (b:(form)list))
                                ==> (?(a:(form)list) 
                                         (b:(form)list).
                                         (a:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (b:(form)list) IN
                                         (W1:(form)list->bool) /\
                                         (f:(form)list->A)
                                         (x:(form)list) =
                                         (f:(form)list->A)
                                         (a:(form)list) /\
                                         (f:(form)list->A)
                                         (x'':(form)list) =
                                         (f:(form)list->A)
                                         (b:(form)list) /\
                                         (R1:(form)list->(form)list->bool)
                                         (a:(form)list)
                                         (b:(form)list)))) [24]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (HYP_TAC "itf1: _ _ _ _ trans" (REWRITE_RULE [ITF])),3,7,6,14,22;
          !(x:A) (y:A) (z:A).
              (x:A) IN
              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
              (f:(form)list->A)
              (W1:(form)list->bool) /\
              (y:A) IN
              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
              (f:(form)list->A)
              (W1:(form)list->bool) /\
              (z:A) IN
              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
              (f:(form)list->A)
              (W1:(form)list->bool) /\
              (?(a:(form)list) (b:(form)list).
                   (a:(form)list) IN (W1:(form)list->bool) /\
                   (b:(form)list) IN (W1:(form)list->bool) /\
                   (x:A) = (f:(form)list->A) (a:(form)list) /\
                   (y:A) = (f:(form)list->A) (b:(form)list) /\
                   (R1:(form)list->(form)list->bool) (a:(form)list)
                   (b:(form)list)) /\
              (?(a:(form)list) (b:(form)list).
                   (a:(form)list) IN (W1:(form)list->bool) /\
                   (b:(form)list) IN (W1:(form)list->bool) /\
                   (y:A) = (f:(form)list->A) (a:(form)list) /\
                   (z:A) = (f:(form)list->A) (b:(form)list) /\
                   (R1:(form)list->(form)list->bool) (a:(form)list)
                   (b:(form)list))
              ==> (?(a:(form)list) (b:(form)list).
                       (a:(form)list) IN (W1:(form)list->bool) /\
                       (b:(form)list) IN (W1:(form)list->bool) /\
                       (x:A) = (f:(form)list->A) (a:(form)list) /\
                       (z:A) = (f:(form)list->A) (b:(form)list) /\
                       (R1:(form)list->(form)list->bool) (a:(form)list)
                       (b:(form)list)) [25]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]),3,7,6,14,24;
          (!(x:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool)
               ==> ~(?(a:(form)list) (b:(form)list).
                         (a:(form)list) IN (W1:(form)list->bool) /\
                         (b:(form)list) IN (W1:(form)list->bool) /\
                         (x:A) = (f:(form)list->A) (a:(form)list) /\
                         (x:A) = (f:(form)list->A) (b:(form)list) /\
                         (R1:(form)list->(form)list->bool)
                         (a:(form)list)
                         (b:(form)list))) /\
          (!(x:A) (y:A) (z:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (y:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (z:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (y:A) = (f:(form)list->A) (a:(form)list) /\
                    (z:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (z:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))) [26]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 2 (CONJ_TAC),3,7,6,14,21,25;
          (FINITE:(A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
          (W1:(form)list->bool)) /\
          (!(x:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool)
               ==> ~(?(a:(form)list) (b:(form)list).
                         (a:(form)list) IN (W1:(form)list->bool) /\
                         (b:(form)list) IN (W1:(form)list->bool) /\
                         (x:A) = (f:(form)list->A) (a:(form)list) /\
                         (x:A) = (f:(form)list->A) (b:(form)list) /\
                         (R1:(form)list->(form)list->bool)
                         (a:(form)list)
                         (b:(form)list))) /\
          (!(x:A) (y:A) (z:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (y:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (z:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (y:A) = (f:(form)list->A) (a:(form)list) /\
                    (z:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (z:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))) [27]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 2 (CONJ_TAC),3,7,6,14,17,26;
          (!(x:A) (y:A).
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (x:A) IN
                   (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                   (f:(form)list->A)
                   (W1:(form)list->bool) /\
                   (y:A) IN
                   (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                   (f:(form)list->A)
                   (W1:(form)list->bool)) /\
          (FINITE:(A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
          (W1:(form)list->bool)) /\
          (!(x:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool)
               ==> ~(?(a:(form)list) (b:(form)list).
                         (a:(form)list) IN (W1:(form)list->bool) /\
                         (b:(form)list) IN (W1:(form)list->bool) /\
                         (x:A) = (f:(form)list->A) (a:(form)list) /\
                         (x:A) = (f:(form)list->A) (b:(form)list) /\
                         (R1:(form)list->(form)list->bool)
                         (a:(form)list)
                         (b:(form)list))) /\
          (!(x:A) (y:A) (z:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (y:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (z:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (y:A) = (f:(form)list->A) (a:(form)list) /\
                    (z:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (z:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))) [28]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 2 (CONJ_TAC),3,7,6,14,16,27;
          ~((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
            (f:(form)list->A)
            (W1:(form)list->bool) =
            {}) /\
          (!(x:A) (y:A).
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (x:A) IN
                   (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                   (f:(form)list->A)
                   (W1:(form)list->bool) /\
                   (y:A) IN
                   (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                   (f:(form)list->A)
                   (W1:(form)list->bool)) /\
          (FINITE:(A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
          (W1:(form)list->bool)) /\
          (!(x:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool)
               ==> ~(?(a:(form)list) (b:(form)list).
                         (a:(form)list) IN (W1:(form)list->bool) /\
                         (b:(form)list) IN (W1:(form)list->bool) /\
                         (x:A) = (f:(form)list->A) (a:(form)list) /\
                         (x:A) = (f:(form)list->A) (b:(form)list) /\
                         (R1:(form)list->(form)list->bool)
                         (a:(form)list)
                         (b:(form)list))) /\
          (!(x:A) (y:A) (z:A).
               (x:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (y:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (z:A) IN
               (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)) /\
               (?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (y:A) = (f:(form)list->A) (a:(form)list) /\
                    (z:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))
               ==> (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (z:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))) [29]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 2 (CONJ_TAC),3,7,6,14,15,28;
          (ITF:(A->bool)#(A->A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
           (W1:(form)list->bool),
           (\(x:A) (y:A).
                ?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))) [30]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (REWRITE_TAC [ITF]),3,7,6,14,29;
          !(w2:A) (w1:(form)list).
              (w1:(form)list) IN (W1:(form)list->bool) /\
              (w2:A) = (f:(form)list->A) (w1:(form)list)
              ==> (w1:(form)list) IN (W1:(form)list->bool) /\
                  (w2:A) IN
                  (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                  (f:(form)list->A)
                  (W1:(form)list->bool) /\
                  (!(a:(char)list).
                       (V1:(char)list->(form)list->bool) (a:(char)list)
                       (w1:(form)list) =
                       (?(x:(form)list).
                            (w2:A) = (f:(form)list->A) (x:(form)list) /\
                            (V1:(char)list->(form)list->bool)
                            (a:(char)list)
                            (x:(form)list))) /\
                  (!(w1':(form)list).
                       (R1:(form)list->(form)list->bool)
                       (w1:(form)list)
                       (w1':(form)list)
                       ==> (?(w2':A).
                                (w2':A) IN
                                (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                                (f:(form)list->A)
                                (W1:(form)list->bool) /\
                                ((w1':(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (w2':A) =
                                 (f:(form)list->A) (w1':(form)list)) /\
                                (?(a:(form)list) (b:(form)list).
                                     (a:(form)list) IN
                                     (W1:(form)list->bool) /\
                                     (b:(form)list) IN
                                     (W1:(form)list->bool) /\
                                     (w2:A) =
                                     (f:(form)list->A) (a:(form)list) /\
                                     (w2':A) =
                                     (f:(form)list->A) (b:(form)list) /\
                                     (R1:(form)list->(form)list->bool)
                                     (a:(form)list)
                                     (b:(form)list)))) /\
                  (!(w2':A).
                       (?(a:(form)list) (b:(form)list).
                            (a:(form)list) IN (W1:(form)list->bool) /\
                            (b:(form)list) IN (W1:(form)list->bool) /\
                            (w2:A) = (f:(form)list->A) (a:(form)list) /\
                            (w2':A) = (f:(form)list->A) (b:(form)list) /\
                            (R1:(form)list->(form)list->bool)
                            (a:(form)list)
                            (b:(form)list))
                       ==> (?(w1':(form)list).
                                (w1':(form)list) IN
                                (W1:(form)list->bool) /\
                                ((w1':(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (w2':A) =
                                 (f:(form)list->A) (w1':(form)list)) /\
                                (R1:(form)list->(form)list->bool)
                                (w1:(form)list)
                                (w1':(form)list))) [31]
          proof
            let w2 be A;
            let w1 be (form)list;
            (w2:A) = (f:(form)list->A) (w1:(form)list)
            ==> (w1:(form)list) IN (W1:(form)list->bool)
            ==> (w1:(form)list) IN (W1:(form)list->bool) /\
                (w2:A) IN
                (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                (f:(form)list->A)
                (W1:(form)list->bool) /\
                (!(a:(char)list).
                     (V1:(char)list->(form)list->bool) (a:(char)list)
                     (w1:(form)list) =
                     (?(x:(form)list).
                          (w2:A) = (f:(form)list->A) (x:(form)list) /\
                          (V1:(char)list->(form)list->bool)
                          (a:(char)list)
                          (x:(form)list))) /\
                (!(w1':(form)list).
                     (R1:(form)list->(form)list->bool) (w1:(form)list)
                     (w1':(form)list)
                     ==> (?(w2':A).
                              (w2':A) IN
                              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                              (f:(form)list->A)
                              (W1:(form)list->bool) /\
                              ((w1':(form)list) IN
                               (W1:(form)list->bool) /\
                               (w2':A) =
                               (f:(form)list->A) (w1':(form)list)) /\
                              (?(a:(form)list) (b:(form)list).
                                   (a:(form)list) IN
                                   (W1:(form)list->bool) /\
                                   (b:(form)list) IN
                                   (W1:(form)list->bool) /\
                                   (w2:A) =
                                   (f:(form)list->A) (a:(form)list) /\
                                   (w2':A) =
                                   (f:(form)list->A) (b:(form)list) /\
                                   (R1:(form)list->(form)list->bool)
                                   (a:(form)list)
                                   (b:(form)list)))) /\
                (!(w2':A).
                     (?(a:(form)list) (b:(form)list).
                          (a:(form)list) IN (W1:(form)list->bool) /\
                          (b:(form)list) IN (W1:(form)list->bool) /\
                          (w2:A) = (f:(form)list->A) (a:(form)list) /\
                          (w2':A) = (f:(form)list->A) (b:(form)list) /\
                          (R1:(form)list->(form)list->bool)
                          (a:(form)list)
                          (b:(form)list))
                     ==> (?(w1':(form)list).
                              (w1':(form)list) IN (W1:(form)list->bool) /\
                              ((w1':(form)list) IN
                               (W1:(form)list->bool) /\
                               (w2':A) =
                               (f:(form)list->A) (w1':(form)list)) /\
                              (R1:(form)list->(form)list->bool)
                              (w1:(form)list)
                              (w1':(form)list))) [32]
            proof
              assume (w2:A) = (f:(form)list->A) (w1:(form)list) [33];
              assume (w1:(form)list) IN (W1:(form)list->bool) [34];
              !(a:(char)list).
                  (V1:(char)list->(form)list->bool) (a:(char)list)
                  (w1:(form)list) =
                  (?(x:(form)list).
                       (f:(form)list->A) (w1:(form)list) =
                       (f:(form)list->A) (x:(form)list) /\
                       (V1:(char)list->(form)list->bool) (a:(char)list)
                       (x:(form)list)) [35]
                by MIZ3_HOL_CONTEXT ["A"; "itf1"; "inj"; ""] (HYP MESON_TAC "inj" []),3,7,14,34;
              !(w1':(form)list).
                  (R1:(form)list->(form)list->bool) (w1:(form)list)
                  (w1':(form)list)
                  ==> (?(w2':A).
                           (w2':A) IN
                           (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                           (f:(form)list->A)
                           (W1:(form)list->bool) /\
                           ((w1':(form)list) IN (W1:(form)list->bool) /\
                            (w2':A) =
                            (f:(form)list->A) (w1':(form)list)) /\
                           (?(a:(form)list) (b:(form)list).
                                (a:(form)list) IN (W1:(form)list->bool) /\
                                (b:(form)list) IN (W1:(form)list->bool) /\
                                (f:(form)list->A) (w1:(form)list) =
                                (f:(form)list->A) (a:(form)list) /\
                                (w2':A) =
                                (f:(form)list->A) (b:(form)list) /\
                                (R1:(form)list->(form)list->bool)
                                (a:(form)list)
                                (b:(form)list))) [36]
              proof
                let w1' be (form)list;
                assume (R1:(form)list->(form)list->bool)
                       (w1:(form)list)
                       (w1':(form)list) [37];
                ?(x:(form)list).
                    (x:(form)list) IN (W1:(form)list->bool) /\
                    ((w1':(form)list) IN (W1:(form)list->bool) /\
                     (f:(form)list->A) (x:(form)list) =
                     (f:(form)list->A) (w1':(form)list)) /\
                    (?(a:(form)list) (b:(form)list).
                         (a:(form)list) IN (W1:(form)list->bool) /\
                         (b:(form)list) IN (W1:(form)list->bool) /\
                         (f:(form)list->A) (w1:(form)list) =
                         (f:(form)list->A) (a:(form)list) /\
                         (f:(form)list->A) (x:(form)list) =
                         (f:(form)list->A) (b:(form)list) /\
                         (R1:(form)list->(form)list->bool)
                         (a:(form)list)
                         (b:(form)list)) [38]
                  by MIZ3_HOL_CONTEXT ["A"; "itf1"; "inj"; ""; ""] (ASM_MESON_TAC [ITF]),3,7,14,34,37;
              qed
                by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE]),3,7,14,34,37,38;
              !(w2':A).
                  (?(a:(form)list) (b:(form)list).
                       (a:(form)list) IN (W1:(form)list->bool) /\
                       (b:(form)list) IN (W1:(form)list->bool) /\
                       (f:(form)list->A) (w1:(form)list) =
                       (f:(form)list->A) (a:(form)list) /\
                       (w2':A) = (f:(form)list->A) (b:(form)list) /\
                       (R1:(form)list->(form)list->bool) (a:(form)list)
                       (b:(form)list))
                  ==> (?(w1':(form)list).
                           (w1':(form)list) IN (W1:(form)list->bool) /\
                           ((w1':(form)list) IN (W1:(form)list->bool) /\
                            (w2':A) =
                            (f:(form)list->A) (w1':(form)list)) /\
                           (R1:(form)list->(form)list->bool)
                           (w1:(form)list)
                           (w1':(form)list)) [39]
                by MIZ3_HOL_CONTEXT ["A"; "itf1"; "inj"; ""] (ASM_MESON_TAC []),3,7,14,34;
              (!(w1':(form)list).
                   (R1:(form)list->(form)list->bool) (w1:(form)list)
                   (w1':(form)list)
                   ==> (?(w2':A).
                            (w2':A) IN
                            (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                            (f:(form)list->A)
                            (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (?(a:(form)list) (b:(form)list).
                                 (a:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (b:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (f:(form)list->A) (w1:(form)list) =
                                 (f:(form)list->A) (a:(form)list) /\
                                 (w2':A) =
                                 (f:(form)list->A) (b:(form)list) /\
                                 (R1:(form)list->(form)list->bool)
                                 (a:(form)list)
                                 (b:(form)list)))) /\
              (!(w2':A).
                   (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (f:(form)list->A) (w1:(form)list) =
                        (f:(form)list->A) (a:(form)list) /\
                        (w2':A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))
                   ==> (?(w1':(form)list).
                            (w1':(form)list) IN (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (R1:(form)list->(form)list->bool)
                            (w1:(form)list)
                            (w1':(form)list))) [40]
                by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"; ""] 2 (CONJ_TAC),3,7,14,34,36,39;
              (!(a:(char)list).
                   (V1:(char)list->(form)list->bool) (a:(char)list)
                   (w1:(form)list) =
                   (?(x:(form)list).
                        (f:(form)list->A) (w1:(form)list) =
                        (f:(form)list->A) (x:(form)list) /\
                        (V1:(char)list->(form)list->bool)
                        (a:(char)list)
                        (x:(form)list))) /\
              (!(w1':(form)list).
                   (R1:(form)list->(form)list->bool) (w1:(form)list)
                   (w1':(form)list)
                   ==> (?(w2':A).
                            (w2':A) IN
                            (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                            (f:(form)list->A)
                            (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (?(a:(form)list) (b:(form)list).
                                 (a:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (b:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (f:(form)list->A) (w1:(form)list) =
                                 (f:(form)list->A) (a:(form)list) /\
                                 (w2':A) =
                                 (f:(form)list->A) (b:(form)list) /\
                                 (R1:(form)list->(form)list->bool)
                                 (a:(form)list)
                                 (b:(form)list)))) /\
              (!(w2':A).
                   (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (f:(form)list->A) (w1:(form)list) =
                        (f:(form)list->A) (a:(form)list) /\
                        (w2':A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))
                   ==> (?(w1':(form)list).
                            (w1':(form)list) IN (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (R1:(form)list->(form)list->bool)
                            (w1:(form)list)
                            (w1':(form)list))) [41]
                by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"; ""] 2 (CONJ_TAC),3,7,14,34,35,40;
              (w1:(form)list) IN (W1:(form)list->bool) /\
              (f:(form)list->A) (w1:(form)list) IN
              (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
              (f:(form)list->A)
              (W1:(form)list->bool) /\
              (!(a:(char)list).
                   (V1:(char)list->(form)list->bool) (a:(char)list)
                   (w1:(form)list) =
                   (?(x:(form)list).
                        (f:(form)list->A) (w1:(form)list) =
                        (f:(form)list->A) (x:(form)list) /\
                        (V1:(char)list->(form)list->bool)
                        (a:(char)list)
                        (x:(form)list))) /\
              (!(w1':(form)list).
                   (R1:(form)list->(form)list->bool) (w1:(form)list)
                   (w1':(form)list)
                   ==> (?(w2':A).
                            (w2':A) IN
                            (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                            (f:(form)list->A)
                            (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (?(a:(form)list) (b:(form)list).
                                 (a:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (b:(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (f:(form)list->A) (w1:(form)list) =
                                 (f:(form)list->A) (a:(form)list) /\
                                 (w2':A) =
                                 (f:(form)list->A) (b:(form)list) /\
                                 (R1:(form)list->(form)list->bool)
                                 (a:(form)list)
                                 (b:(form)list)))) /\
              (!(w2':A).
                   (?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (f:(form)list->A) (w1:(form)list) =
                        (f:(form)list->A) (a:(form)list) /\
                        (w2':A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list))
                   ==> (?(w1':(form)list).
                            (w1':(form)list) IN (W1:(form)list->bool) /\
                            ((w1':(form)list) IN (W1:(form)list->bool) /\
                             (w2':A) =
                             (f:(form)list->A) (w1':(form)list)) /\
                            (R1:(form)list->(form)list->bool)
                            (w1:(form)list)
                            (w1':(form)list))) [42]
                by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"; ""] 1 (ASM_SIMP_TAC [FUN_IN_IMAGE]),3,7,14,34,41;
            qed
              by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"; ""; ""] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),3,7,14,34,33,42;
          qed
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"] 1 (STRIP_TAC),3,7,14,32;
          !(w1:(form)list) (w2:A).
              (w1:(form)list) IN (W1:(form)list->bool) /\
              (w2:A) = (f:(form)list->A) (w1:(form)list)
              ==> (w1:(form)list) IN (W1:(form)list->bool) /\
                  (w2:A) IN
                  (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                  (f:(form)list->A)
                  (W1:(form)list->bool) /\
                  (!(a:(char)list).
                       (V1:(char)list->(form)list->bool) (a:(char)list)
                       (w1:(form)list) =
                       (?(x:(form)list).
                            (w2:A) = (f:(form)list->A) (x:(form)list) /\
                            (V1:(char)list->(form)list->bool)
                            (a:(char)list)
                            (x:(form)list))) /\
                  (!(w1':(form)list).
                       (R1:(form)list->(form)list->bool)
                       (w1:(form)list)
                       (w1':(form)list)
                       ==> (?(w2':A).
                                (w2':A) IN
                                (IMAGE:((form)list->A)->((form)list->bool)->A->bool)
                                (f:(form)list->A)
                                (W1:(form)list->bool) /\
                                ((w1':(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (w2':A) =
                                 (f:(form)list->A) (w1':(form)list)) /\
                                (?(a:(form)list) (b:(form)list).
                                     (a:(form)list) IN
                                     (W1:(form)list->bool) /\
                                     (b:(form)list) IN
                                     (W1:(form)list->bool) /\
                                     (w2:A) =
                                     (f:(form)list->A) (a:(form)list) /\
                                     (w2':A) =
                                     (f:(form)list->A) (b:(form)list) /\
                                     (R1:(form)list->(form)list->bool)
                                     (a:(form)list)
                                     (b:(form)list)))) /\
                  (!(w2':A).
                       (?(a:(form)list) (b:(form)list).
                            (a:(form)list) IN (W1:(form)list->bool) /\
                            (b:(form)list) IN (W1:(form)list->bool) /\
                            (w2:A) = (f:(form)list->A) (a:(form)list) /\
                            (w2':A) = (f:(form)list->A) (b:(form)list) /\
                            (R1:(form)list->(form)list->bool)
                            (a:(form)list)
                            (b:(form)list))
                       ==> (?(w1':(form)list).
                                (w1':(form)list) IN
                                (W1:(form)list->bool) /\
                                ((w1':(form)list) IN
                                 (W1:(form)list->bool) /\
                                 (w2':A) =
                                 (f:(form)list->A) (w1':(form)list)) /\
                                (R1:(form)list->(form)list->bool)
                                (w1:(form)list)
                                (w1':(form)list))) [43]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "inj"] 1 (REPEAT GEN_TAC),3,7,14,31;
          (BISIMIMULATION:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->((form)list->A->bool)->bool)
          ((W1:(form)list->bool),
           (R1:(form)list->(form)list->bool),
           (V1:(char)list->(form)list->bool))
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
           (W1:(form)list->bool),
           (\(x:A) (y:A).
                ?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)),
           (\(a:(char)list) (w:A).
                ?(x:(form)list).
                    (w:A) = (f:(form)list->A) (x:(form)list) /\
                    (V1:(char)list->(form)list->bool) (a:(char)list)
                    (x:(form)list)))
          (\(w1:(form)list) (w2:A).
               (w1:(form)list) IN (W1:(form)list->bool) /\
               (w2:A) = (f:(form)list->A) (w1:(form)list)) /\
          (\(w1:(form)list) (w2:A).
               (w1:(form)list) IN (W1:(form)list->bool) /\
               (w2:A) = (f:(form)list->A) (w1:(form)list))
          (w1:(form)list)
          ((f:(form)list->A) (w1:(form)list)) [44]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (ASM_REWRITE_TAC [BISIMIMULATION])),3,7,6,14,43;
          ?(Z:(form)list->A->bool).
              (BISIMIMULATION:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->((form)list->A->bool)->bool)
              ((W1:(form)list->bool),
               (R1:(form)list->(form)list->bool),
               (V1:(char)list->(form)list->bool))
              ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
               (f:(form)list->A)
               (W1:(form)list->bool),
               (\(x:A) (y:A).
                    ?(a:(form)list) (b:(form)list).
                        (a:(form)list) IN (W1:(form)list->bool) /\
                        (b:(form)list) IN (W1:(form)list->bool) /\
                        (x:A) = (f:(form)list->A) (a:(form)list) /\
                        (y:A) = (f:(form)list->A) (b:(form)list) /\
                        (R1:(form)list->(form)list->bool)
                        (a:(form)list)
                        (b:(form)list)),
               (\(a:(char)list) (w:A).
                    ?(x:(form)list).
                        (w:A) = (f:(form)list->A) (x:(form)list) /\
                        (V1:(char)list->(form)list->bool)
                        (a:(char)list)
                        (x:(form)list)))
              (Z:(form)list->A->bool) /\
              (Z:(form)list->A->bool) (w1:(form)list)
              ((f:(form)list->A) (w1:(form)list)) [45]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (EXISTS_TAC (parse_term "\\w1:form list w2:A. w1 IN W1 /\\ w2 = f w1")),3,7,6,14,44;
          (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
          ((W1:(form)list->bool),
           (R1:(form)list->(form)list->bool),
           (V1:(char)list->(form)list->bool))
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
           (W1:(form)list->bool),
           (\(x:A) (y:A).
                ?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)),
           (\(a:(char)list) (w:A).
                ?(x:(form)list).
                    (w:A) = (f:(form)list->A) (x:(form)list) /\
                    (V1:(char)list->(form)list->bool) (a:(char)list)
                    (x:(form)list)))
          (w1:(form)list)
          ((f:(form)list->A) (w1:(form)list)) [46]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (REWRITE_TAC [BISIMILAR]),3,7,6,14,45;
          (ITF:(A->bool)#(A->A->bool)->bool)
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
           (W1:(form)list->bool),
           (\(x:A) (y:A).
                ?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list))) /\
          (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
          ((W1:(form)list->bool),
           (R1:(form)list->(form)list->bool),
           (V1:(char)list->(form)list->bool))
          ((IMAGE:((form)list->A)->((form)list->bool)->A->bool)
           (f:(form)list->A)
           (W1:(form)list->bool),
           (\(x:A) (y:A).
                ?(a:(form)list) (b:(form)list).
                    (a:(form)list) IN (W1:(form)list->bool) /\
                    (b:(form)list) IN (W1:(form)list->bool) /\
                    (x:A) = (f:(form)list->A) (a:(form)list) /\
                    (y:A) = (f:(form)list->A) (b:(form)list) /\
                    (R1:(form)list->(form)list->bool) (a:(form)list)
                    (b:(form)list)),
           (\(a:(char)list) (w:A).
                ?(x:(form)list).
                    (w:A) = (f:(form)list->A) (x:(form)list) /\
                    (V1:(char)list->(form)list->bool) (a:(char)list)
                    (x:(form)list)))
          (w1:(form)list)
          ((f:(form)list->A) (w1:(form)list)) [47]
            by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 2 (CONJ_TAC),3,7,6,14,30,46;
          ?(W2:A->bool) (R2:A->A->bool) (V2:(char)list->A->bool) 
              (w2:A).
              (ITF:(A->bool)#(A->A->bool)->bool)
              ((W2:A->bool),(R2:A->A->bool)) /\
              (BISIMILAR:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->(A->bool)#(A->A->bool)#((char)list->A->bool)->(form)list->A->bool)
              ((W1:(form)list->bool),
               (R1:(form)list->(form)list->bool),
               (V1:(char)list->(form)list->bool))
              ((W2:A->bool),(R2:A->A->bool),(V2:(char)list->A->bool))
              (w1:(form)list)
              (w2:A) [48] by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "IMAGE (f:form list->A) W1";
  parse_term
    "\\x y:A. ?a b:form list.\n        a IN W1 /\\ b IN W1 /\\ x = f a /\\ y = f b /\\ R1 a b";
  parse_term "\\a:string w:A. ?x:form list. w = f x /\\ V1 a x";
  parse_term "f (w1:form list):A"]),3,7,6,14,47;
        qed
          by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"; "inj"] 1 (ALL_TAC),3,7,6,14,48;
      qed
        by MIZ3_HOL_BRANCHES ["A"; "itf1"; "w1"] 2 (CLAIM_TAC "@f. inj"
  (parse_term "?f:form list->A. (!x y. f x = f y ==> x = y)")),3,7,6,12,13;
    qed by MIZ3_HOL_BRANCHES ["A"] 1 (INTRO_TAC "itf1 w1"),3,5;
  qed by MIZ3_HOL_BRANCHES ["A"] 1 (MATCH_MP_TAC BISIMILAR_VALID),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "INFINITE (:A)\n     ==> !p. ITF:(A->bool)#(A->A->bool)->bool |= p\n             ==> ITF:(form list->bool)#(form list->form list->bool)->bool |= p")
  (fun th -> MESON_TAC [th; COMPLETENESS_THEOREM])),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Simple decision procedure for GL.                                         *)
(* ------------------------------------------------------------------------- *)

let GL_TAC : tactic =
  MATCH_MP_TAC COMPLETENESS_THEOREM THEN
  REWRITE_TAC[valid; FORALL_PAIR_THM; holds_in; holds;
              ITF; GSYM MEMBER_NOT_EMPTY] THEN
  MESON_TAC[];;

let GL_RULE tm =
  prove(tm, REPEAT GEN_TAC THEN GL_TAC);;

(Miz3_inline.theorem "@binding:GL/completeness.ml:907:0:__miz3_expression_907_0:0" {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    ((p:form) && (q:form) && (r:form) --> (p:form) && (r:form)) [1] by ACCEPT_TAC (GL_RULE (parse_term "!p q r. |-- (p && q && r --> p && r)"));
|miz});;
(Miz3_inline.theorem "@binding:GL/completeness.ml:908:0:__miz3_expression_908_0:0" {miz|!(p:form). (|-- :form->bool) (Box (p:form) --> Box Box (p:form)) [1] by ACCEPT_TAC (GL_RULE (parse_term "!p. |-- (Box p --> Box (Box p))"));
|miz});;
(Miz3_inline.theorem "@binding:GL/completeness.ml:909:0:__miz3_expression_909_0:0" {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box ((p:form) --> (q:form)) && Box (p:form) --> Box (q:form)) [1] by ACCEPT_TAC (GL_RULE (parse_term "!p q. |-- (Box (p --> q) && Box p --> Box q)"));
|miz});;
(* GL_RULE `!p. |-- (Box (Box p --> p) --> Box p)`;; *)
(* GL_RULE `|-- (Box (Box False --> False) --> Box False)`;; *)

(* GL_box_iff_th *)
(Miz3_inline.theorem "@binding:GL/completeness.ml:914:0:__miz3_expression_914_0:0" {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box ((p:form) <-> (q:form)) --> (Box (p:form) <-> Box (q:form))) [1] by ACCEPT_TAC (GL_RULE (parse_term "!p q. |-- (Box (p <-> q) --> (Box p <-> Box q))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Invariance by permutation.                                                *)
(* ------------------------------------------------------------------------- *)

let SET_OF_LIST_EQ_IMP_MEM = Miz3_inline.prove
 (`!l m x:A. set_of_list l = set_of_list m /\ MEM x l
             ==> MEM x m`,
  ("@binding:GL/completeness.ml:920:4:SET_OF_LIST_EQ_IMP_MEM:0", {miz|!(l:(A)list) (m:(A)list) (x:A).
    (set_of_list:(A)list->A->bool) (l:(A)list) =
    (set_of_list:(A)list->A->bool) (m:(A)list) /\
    (MEM:A->(A)list->bool) (x:A) (l:(A)list)
    ==> (MEM:A->(A)list->bool) (x:A) (m:(A)list) [1]
proof
  let l m be (A)list;
  let x be A;
  (set_of_list:(A)list->A->bool) (l:(A)list) =
  (set_of_list:(A)list->A->bool) (m:(A)list) /\
  (x:A) IN (set_of_list:(A)list->A->bool) (l:(A)list)
  ==> (x:A) IN (set_of_list:(A)list->A->bool) (m:(A)list) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST]),2;
|miz}));;

let SET_OF_LIST_EQ_CONJLIST = Miz3_inline.prove
 (`!X Y. set_of_list X = set_of_list Y
         ==> |-- (CONJLIST X --> CONJLIST Y)`,
  ("@binding:GL/completeness.ml:925:4:SET_OF_LIST_EQ_CONJLIST:0", {miz|!(X:(form)list) (Y:(form)list).
    (set_of_list:(form)list->form->bool) (X:(form)list) =
    (set_of_list:(form)list->form->bool) (Y:(form)list)
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) -->
         (CONJLIST:(form)list->form) (Y:(form)list)) [1]
proof
  let X Y be (form)list;
  assume (set_of_list:(form)list->form->bool) (X:(form)list) =
         (set_of_list:(form)list->form->bool) (Y:(form)list) [2];
  !(p:form).
      (MEM:form->(form)list->bool) (p:form) (Y:(form)list)
      ==> (?(q:form).
               (MEM:form->(form)list->bool) (q:form) (X:(form)list) /\
               (|-- :form->bool) ((q:form) --> (p:form))) [3]
  proof
    let p be form;
    assume (MEM:form->(form)list->bool) (p:form) (Y:(form)list) [4];
    (MEM:form->(form)list->bool) (p:form) (X:(form)list) [5]
      by MIZ3_HOL_CONTEXT [""; "p"] (ASM_MESON_TAC [SET_OF_LIST_EQ_IMP_MEM]),2,4;
    (MEM:form->(form)list->bool) (p:form) (X:(form)list) /\
    (|-- :form->bool) ((p:form) --> (p:form)) [6]
      by MIZ3_HOL_BRANCHES [""; "p"] 1 (REWRITE_TAC [GL_imp_refl_th]),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; "p"] 1 (EXISTS_TAC (parse_term "p:form")),2,4,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONJLIST_IMP),2,3;
|miz}));;

let SET_OF_LIST_EQ_CONJLIST_EQ = Miz3_inline.prove
 (`!X Y. set_of_list X = set_of_list Y
         ==> |-- (CONJLIST X <-> CONJLIST Y)`,
  ("@binding:GL/completeness.ml:932:4:SET_OF_LIST_EQ_CONJLIST_EQ:0", {miz|!(X:(form)list) (Y:(form)list).
    (set_of_list:(form)list->form->bool) (X:(form)list) =
    (set_of_list:(form)list->form->bool) (Y:(form)list)
    ==> (|-- :form->bool)
        ((CONJLIST:(form)list->form) (X:(form)list) <->
         (CONJLIST:(form)list->form) (Y:(form)list)) [1]
proof
  !(X:(form)list) (Y:(form)list).
      (set_of_list:(form)list->form->bool) (X:(form)list) =
      (set_of_list:(form)list->form->bool) (Y:(form)list)
      ==> (|-- :form->bool)
          ((CONJLIST:(form)list->form) (X:(form)list) -->
           (CONJLIST:(form)list->form) (Y:(form)list)) /\
          (|-- :form->bool)
          ((CONJLIST:(form)list->form) (Y:(form)list) -->
           (CONJLIST:(form)list->form) (X:(form)list)) [2]
    by MESON_TAC [SET_OF_LIST_EQ_CONJLIST];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def]),2;
|miz}));;

let SET_OF_LIST_EQ_CONSISTENT = Miz3_inline.prove
 (`!X Y. set_of_list X = set_of_list Y /\ CONSISTENT X
         ==> CONSISTENT Y`,
  ("@binding:GL/completeness.ml:937:4:SET_OF_LIST_EQ_CONSISTENT:0", {miz|!(X:(form)list) (Y:(form)list).
    (set_of_list:(form)list->form->bool) (X:(form)list) =
    (set_of_list:(form)list->form->bool) (Y:(form)list) /\
    (CONSISTENT:(form)list->bool) (X:(form)list)
    ==> (CONSISTENT:(form)list->bool) (Y:(form)list) [1]
proof
  !(X:(form)list) (Y:(form)list).
      (|-- :form->bool)
      (Not (CONJLIST:(form)list->form) (Y:(form)list))
      ==> ~(|-- :form->bool)
           (Not (CONJLIST:(form)list->form) (X:(form)list))
      ==> (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (Y:(form)list)
      ==> (F:bool) [2]
  proof
    let X Y be (form)list;
    assume (|-- :form->bool)
           (Not (CONJLIST:(form)list->form) (Y:(form)list)) [3];
    assume ~(|-- :form->bool)
            (Not (CONJLIST:(form)list->form) (X:(form)list)) [4];
    assume (set_of_list:(form)list->form->bool) (X:(form)list) =
           (set_of_list:(form)list->form->bool) (Y:(form)list) [5];
    (|-- :form->bool)
    ((CONJLIST:(form)list->form) (X:(form)list) -->
     (CONJLIST:(form)list->form) (Y:(form)list)) [6]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (MATCH_MP_TAC SET_OF_LIST_EQ_CONJLIST),5,3,5;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form) (Y:(form)list) -->
     Not (CONJLIST:(form)list->form) (X:(form)list)) [7]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (MATCH_MP_TAC GL_contrapos),5,3,6;
    (|-- :form->bool)
    (Not (CONJLIST:(form)list->form) (Y:(form)list) -->
     Not (CONJLIST:(form)list->form) (X:(form)list)) /\
    (|-- :form->bool) (Not (CONJLIST:(form)list->form) (Y:(form)list)) [8]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (ASM_REWRITE_TAC []),5,3,7;
    ?(p:form).
        (|-- :form->bool)
        ((p:form) --> Not (CONJLIST:(form)list->form) (X:(form)list)) /\
        (|-- :form->bool) (p:form) [9]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (EXISTS_TAC (parse_term "Not (CONJLIST Y)")),5,3,8;
    (|-- :form->bool) (Not (CONJLIST:(form)list->form) (X:(form)list)) [10]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (MATCH_MP_TAC GL_modusponens),5,3,9;
    ~(|-- :form->bool) (Not (CONJLIST:(form)list->form) (X:(form)list))
    ==> (F:bool) [11]
      by MIZ3_HOL_BRANCHES ["eq"; "p"] 1 (REWRITE_TAC []),5,3,10;
  qed
    by MIZ3_HOL_BRANCHES ["eq"; "hp"; "p"] 1 (REMOVE_THEN "hp" MP_TAC),5,4,3,11;
  !(X:(form)list) (Y:(form)list).
      (set_of_list:(form)list->form->bool) (X:(form)list) =
      (set_of_list:(form)list->form->bool) (Y:(form)list) /\
      ~(|-- :form->bool)
       (Not (CONJLIST:(form)list->form) (X:(form)list))
      ==> ~(|-- :form->bool)
           (Not (CONJLIST:(form)list->form) (Y:(form)list)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!X Y; eq hp; p"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSISTENT]),12;
|miz}));;

let SET_OF_LIST_EQ_MAXIMAL_CONSISTENT = Miz3_inline.prove
 (`!p X Y. set_of_list X = set_of_list Y /\ NOREPETITION Y /\
           MAXIMAL_CONSISTENT p X
           ==> MAXIMAL_CONSISTENT p Y`,
  ("@binding:GL/completeness.ml:946:4:SET_OF_LIST_EQ_MAXIMAL_CONSISTENT:0", {miz|!(p:form) (X:(form)list) (Y:(form)list).
    (set_of_list:(form)list->form->bool) (X:(form)list) =
    (set_of_list:(form)list->form->bool) (Y:(form)list) /\
    (NOREPETITION:(form)list->bool) (Y:(form)list) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form) (X:(form)list)
    ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (Y:(form)list) [1]
proof
  !(p:form) (X:(form)list) (Y:(form)list).
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (NOREPETITION:(form)list->bool) (X:(form)list)
      ==> (CONSISTENT:(form)list->bool) (X:(form)list)
      ==> (NOREPETITION:(form)list->bool) (Y:(form)list)
      ==> (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (Y:(form)list)
      ==> (CONSISTENT:(form)list->bool) (Y:(form)list) [2]
  proof
    let p be form;
    let X Y be (form)list;
    assume !(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list) [3];
    assume (NOREPETITION:(form)list->bool) (X:(form)list) [4];
    assume (CONSISTENT:(form)list->bool) (X:(form)list) [5];
    assume (NOREPETITION:(form)list->bool) (Y:(form)list) [6];
    assume (set_of_list:(form)list->form->bool) (X:(form)list) =
           (set_of_list:(form)list->form->bool) (Y:(form)list) [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SET_OF_LIST_EQ_CONSISTENT]),7,6,5,4,3;
  !(p:form) (X:(form)list) (Y:(form)list).
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (NOREPETITION:(form)list->bool) (X:(form)list)
      ==> (CONSISTENT:(form)list->bool) (X:(form)list)
      ==> (NOREPETITION:(form)list->bool) (Y:(form)list)
      ==> (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (Y:(form)list)
      ==> (NOREPETITION:(form)list->bool) (Y:(form)list) [8]
  proof
    let p be form;
    let X Y be (form)list;
    assume !(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list) [9];
    assume (NOREPETITION:(form)list->bool) (X:(form)list) [10];
    assume (CONSISTENT:(form)list->bool) (X:(form)list) [11];
    assume (NOREPETITION:(form)list->bool) (Y:(form)list) [12];
    assume (set_of_list:(form)list->form->bool) (X:(form)list) =
           (set_of_list:(form)list->form->bool) (Y:(form)list) [13];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),13,12,11,10,9;
  !(p:form) (q:form) (X:(form)list) (Y:(form)list).
      (q:form) SUBFORMULA (p:form)
      ==> (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list))
      ==> (NOREPETITION:(form)list->bool) (X:(form)list)
      ==> (CONSISTENT:(form)list->bool) (X:(form)list)
      ==> (NOREPETITION:(form)list->bool) (Y:(form)list)
      ==> (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (Y:(form)list)
      ==> (MEM:form->(form)list->bool) (q:form) (Y:(form)list) \/
          (MEM:form->(form)list->bool) (Not (q:form)) (Y:(form)list) [14]
  proof
    let p q be form;
    let X Y be (form)list;
    assume (q:form) SUBFORMULA (p:form) [15];
    assume !(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (X:(form)list) [16];
    assume (NOREPETITION:(form)list->bool) (X:(form)list) [17];
    assume (CONSISTENT:(form)list->bool) (X:(form)list) [18];
    assume (NOREPETITION:(form)list->bool) (Y:(form)list) [19];
    assume (set_of_list:(form)list->form->bool) (X:(form)list) =
           (set_of_list:(form)list->form->bool) (Y:(form)list) [20];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SET_OF_LIST_EQ_IMP_MEM]),20,19,18,17,16,15;
  !(p:form) (X:(form)list) (Y:(form)list).
      (set_of_list:(form)list->form->bool) (X:(form)list) =
      (set_of_list:(form)list->form->bool) (Y:(form)list) /\
      (NOREPETITION:(form)list->bool) (Y:(form)list) /\
      (CONSISTENT:(form)list->bool) (X:(form)list) /\
      (NOREPETITION:(form)list->bool) (X:(form)list) /\
      (!(q:form).
           (q:form) SUBFORMULA (p:form)
           ==> (MEM:form->(form)list->bool) (q:form) (X:(form)list) \/
               (MEM:form->(form)list->bool) (Not (q:form))
               (X:(form)list))
      ==> (CONSISTENT:(form)list->bool) (Y:(form)list) /\
          (NOREPETITION:(form)list->bool) (Y:(form)list) /\
          (!(q:form).
               (q:form) SUBFORMULA (p:form)
               ==> (MEM:form->(form)list->bool) (q:form) (Y:(form)list) \/
                   (MEM:form->(form)list->bool) (Not (q:form))
                   (Y:(form)list)) [21]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,8,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAXIMAL_CONSISTENT]),21;
|miz}));;

let SET_OF_LIST_EQ_GL_STANDARD_REL = Miz3_inline.prove
 (`!p u1 u2 w1 w2.
     set_of_list u1 = set_of_list w1 /\ NOREPETITION w1 /\
     set_of_list u2 = set_of_list w2 /\ NOREPETITION w2 /\
     GL_STANDARD_REL p u1 u2
     ==> GL_STANDARD_REL p w1 w2`,
  ("@binding:GL/completeness.ml:955:4:SET_OF_LIST_EQ_GL_STANDARD_REL:0", {miz|!(p:form) (u1:(form)list) (u2:(form)list) (w1:(form)list) 
    (w2:(form)list).
    (set_of_list:(form)list->form->bool) (u1:(form)list) =
    (set_of_list:(form)list->form->bool) (w1:(form)list) /\
    (NOREPETITION:(form)list->bool) (w1:(form)list) /\
    (set_of_list:(form)list->form->bool) (u2:(form)list) =
    (set_of_list:(form)list->form->bool) (w2:(form)list) /\
    (NOREPETITION:(form)list->bool) (w2:(form)list) /\
    (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
    (u1:(form)list)
    (u2:(form)list)
    ==> (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
        (w1:(form)list)
        (w2:(form)list) [1]
proof
  !(u1:(form)list) (u2:(form)list) (w1:(form)list) (w2:(form)list) 
      (p:form).
      (set_of_list:(form)list->form->bool) (u1:(form)list) =
      (set_of_list:(form)list->form->bool) (w1:(form)list) /\
      (NOREPETITION:(form)list->bool) (w1:(form)list) /\
      (set_of_list:(form)list->form->bool) (u2:(form)list) =
      (set_of_list:(form)list->form->bool) (w2:(form)list) /\
      (NOREPETITION:(form)list->bool) (w2:(form)list) /\
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
      (u1:(form)list)
      (u2:(form)list)
      ==> (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
          (w1:(form)list)
          (w2:(form)list) [2]
  proof
    let u1 u2 w1 w2 be (form)list;
    let p be form;
    !(E:form).
        (MEM:form->(form)list->bool) (Not Box (E:form)) (u1:(form)list)
        ==> (MEM:form->(form)list->bool) (Box (E:form)) (u2:(form)list)
        ==> (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (u1:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (u2:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (u2:(form)list))
        ==> (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (u2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form))
        ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (u2:(form)list)
        ==> (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form))
        ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (u1:(form)list)
        ==> (NOREPETITION:(form)list->bool) (w2:(form)list)
        ==> (set_of_list:(form)list->form->bool) (u2:(form)list) =
            (set_of_list:(form)list->form->bool) (w2:(form)list)
        ==> (NOREPETITION:(form)list->bool) (w1:(form)list)
        ==> (set_of_list:(form)list->form->bool) (u1:(form)list) =
            (set_of_list:(form)list->form->bool) (w1:(form)list)
        ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (w1:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (w2:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (w1:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (w2:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (w2:(form)list)) /\
            (?(E:form).
                 (MEM:form->(form)list->bool) (Box (E:form))
                 (w2:(form)list) /\
                 (MEM:form->(form)list->bool) (Not Box (E:form))
                 (w1:(form)list)) [3]
    proof
      let E be form;
      assume (MEM:form->(form)list->bool) (Not Box (E:form))
             (u1:(form)list) [4];
      assume (MEM:form->(form)list->bool) (Box (E:form))
             (u2:(form)list) [5];
      assume !(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (u1:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (u2:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (u2:(form)list) [6];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (u2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [7];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (u2:(form)list) [8];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [9];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (u1:(form)list) [10];
      assume (NOREPETITION:(form)list->bool) (w2:(form)list) [11];
      assume (set_of_list:(form)list->form->bool) (u2:(form)list) =
             (set_of_list:(form)list->form->bool) (w2:(form)list) [12];
      assume (NOREPETITION:(form)list->bool) (w1:(form)list) [13];
      assume (set_of_list:(form)list->form->bool) (u1:(form)list) =
             (set_of_list:(form)list->form->bool) (w1:(form)list) [14];
      ?(X:(form)list).
          (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (w1:(form)list) /\
          (NOREPETITION:(form)list->bool) (w1:(form)list) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (X:(form)list) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4;
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w1:(form)list) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SET_OF_LIST_EQ_MAXIMAL_CONSISTENT),14,13,12,11,10,9,8,7,6,5,4,15;
      !(q:form).
          (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
          ==> (q:form) SUBSENTENCE (p:form) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SET_OF_LIST_EQ_IMP_MEM]),14,13,12,11,10,9,8,7,6,5,4;
      ?(X:(form)list).
          (set_of_list:(form)list->form->bool) (X:(form)list) =
          (set_of_list:(form)list->form->bool) (w2:(form)list) /\
          (NOREPETITION:(form)list->bool) (w2:(form)list) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (X:(form)list) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4;
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w2:(form)list) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SET_OF_LIST_EQ_MAXIMAL_CONSISTENT),14,13,12,11,10,9,8,7,6,5,4,18;
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (w1:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (w2:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (w2:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list)) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SET_OF_LIST_EQ_IMP_MEM]),14,13,12,11,10,9,8,7,6,5,4;
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w2:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (w1:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (w2:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (w2:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,19,20;
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w2:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (w1:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (w2:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (w2:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,17,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,16,22;
    (set_of_list:(form)list->form->bool) (u1:(form)list) =
    (set_of_list:(form)list->form->bool) (w1:(form)list) /\
    (NOREPETITION:(form)list->bool) (w1:(form)list) /\
    (set_of_list:(form)list->form->bool) (u2:(form)list) =
    (set_of_list:(form)list->form->bool) (w2:(form)list) /\
    (NOREPETITION:(form)list->bool) (w2:(form)list) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
    (u1:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) /\
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
    (u2:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (u2:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) /\
    (!(B:form).
         (MEM:form->(form)list->bool) (Box (B:form)) (u1:(form)list)
         ==> (MEM:form->(form)list->bool) (Box (B:form))
             (u2:(form)list) /\
             (MEM:form->(form)list->bool) (B:form) (u2:(form)list)) /\
    (?(E:form).
         (MEM:form->(form)list->bool) (Box (E:form)) (u2:(form)list) /\
         (MEM:form->(form)list->bool) (Not Box (E:form))
         (u1:(form)list))
    ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (w1:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (w2:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (!(B:form).
             (MEM:form->(form)list->bool) (Box (B:form))
             (w1:(form)list)
             ==> (MEM:form->(form)list->bool) (Box (B:form))
                 (w2:(form)list) /\
                 (MEM:form->(form)list->bool) (B:form) (w2:(form)list)) /\
        (?(E:form).
             (MEM:form->(form)list->bool) (Box (E:form))
             (w2:(form)list) /\
             (MEM:form->(form)list->bool) (Not Box (E:form))
             (w1:(form)list)) [23]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_STANDARD_REL]),23;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Countermodel using set of formulae (instead of lists of formulae).        *)
(* ------------------------------------------------------------------------- *)

let GL_STDWORLDS_RULES,GL_STDWORLDS_INDUCT,GL_STDWORLDS_CASES =
  new_inductive_set
  `!M. MAXIMAL_CONSISTENT p M /\
       (!q. MEM q M ==> q SUBSENTENCE p)
       ==> set_of_list M IN GL_STDWORLDS p`;;

let GL_STDREL_RULES,GL_STDREL_INDUCT,GL_STDREL_CASES = new_inductive_definition
  `!w1 w2. GL_STANDARD_REL p w1 w2
           ==> GL_STDREL p (set_of_list w1) (set_of_list w2)`;;

let GL_STDREL_IMP_GL_STDWORLDS = Miz3_inline.prove
 (`!p w1 w2. GL_STDREL p w1 w2 ==>
             w1 IN GL_STDWORLDS p /\
             w2 IN GL_STDWORLDS p`,
  ("@binding:GL/completeness.ml:986:4:GL_STDREL_IMP_GL_STDWORLDS:0", {miz|!(p:form) (w1:form->bool) (w2:form->bool).
    (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
    (w1:form->bool)
    (w2:form->bool)
    ==> (w1:form->bool) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
        (w2:form->bool) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [1]
proof
  let p be form;
  !(E:form) (w2:(form)list) (w1:(form)list).
      (MEM:form->(form)list->bool) (Not Box (E:form)) (w1:(form)list)
      ==> (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list)
      ==> (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (w1:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (w2:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form)
                   (w2:(form)list))
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w2:(form)list)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w1:(form)list)
      ==> (set_of_list:(form)list->form->bool) (w1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [2]
  proof
    let E be form;
    let w2 w1 be (form)list;
    assume (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list) [3];
    assume (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) [4];
    assume !(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (w1:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (w2:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form)
                   (w2:(form)list) [5];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [6];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w2:(form)list) [7];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [8];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w1:(form)list) [9];
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
    (w1:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,8,7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC GL_STDWORLDS_RULES),9,8,7,6,5,4,3,10;
  !(E:form) (w1:(form)list) (w2:(form)list).
      (MEM:form->(form)list->bool) (Not Box (E:form)) (w1:(form)list)
      ==> (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list)
      ==> (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (w1:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (w2:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form)
                   (w2:(form)list))
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w2:(form)list)
      ==> (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form))
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w1:(form)list)
      ==> (set_of_list:(form)list->form->bool) (w2:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [11]
  proof
    let E be form;
    let w1 w2 be (form)list;
    assume (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list) [12];
    assume (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) [13];
    assume !(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (w1:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (w2:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form)
                   (w2:(form)list) [14];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [15];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w2:(form)list) [16];
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [17];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w1:(form)list) [18];
    (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
    (w2:(form)list) /\
    (!(q:form).
         (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
         ==> (q:form) SUBSENTENCE (p:form)) [19]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),18,17,16,15,14,13,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC GL_STDWORLDS_RULES),18,17,16,15,14,13,12,19;
  !(w1:(form)list) (w2:(form)list).
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w1:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (w2:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (w2:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) /\
      (!(B:form).
           (MEM:form->(form)list->bool) (Box (B:form)) (w1:(form)list)
           ==> (MEM:form->(form)list->bool) (Box (B:form))
               (w2:(form)list) /\
               (MEM:form->(form)list->bool) (B:form) (w2:(form)list)) /\
      (?(E:form).
           (MEM:form->(form)list->bool) (Box (E:form)) (w2:(form)list) /\
           (MEM:form->(form)list->bool) (Not Box (E:form))
           (w1:(form)list))
      ==> (set_of_list:(form)list->form->bool) (w1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          (set_of_list:(form)list->form->bool) (w2:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [20]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,11;
  !(w1:(form)list) (w2:(form)list).
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
      (w1:(form)list)
      (w2:(form)list)
      ==> (set_of_list:(form)list->form->bool) (w1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          (set_of_list:(form)list->form->bool) (w2:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_STANDARD_REL]),20;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_STDREL_INDUCT),21;
|miz}));;

let BISIMIMULATION_SET_OF_LIST = Miz3_inline.prove
 (`!p. BISIMIMULATION
       (
         {M | MAXIMAL_CONSISTENT p M /\ (!q. MEM q M ==> q SUBSENTENCE p)},
         GL_STANDARD_REL p,
         (\a w. Atom a SUBFORMULA p /\ MEM (Atom a) w)
       )
       (GL_STDWORLDS p,
        GL_STDREL p,
        (\a w. Atom a SUBFORMULA p /\ Atom a IN w))
       (\w1 w2.
          MAXIMAL_CONSISTENT p w1 /\
          (!q. MEM q w1 ==> q SUBSENTENCE p) /\
          w2 IN GL_STDWORLDS p /\
          set_of_list w1 = w2)`,
  ("@binding:GL/completeness.ml:994:4:BISIMIMULATION_SET_OF_LIST:0", {miz|!(p:form).
    (BISIMIMULATION:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->((form->bool)->bool)#((form->bool)->(form->bool)->bool)#((char)list->(form->bool)->bool)->((form)list->(form->bool)->bool)->bool)
    ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                       (p:form)
                       (M:(form)list) /\
                       (!(q:form).
                            (MEM:form->(form)list->bool) (q:form)
                            (M:(form)list)
                            ==> (q:form) SUBSENTENCE (p:form))},
     (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form),
     (\(a:(char)list) (w:(form)list).
          (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
          (MEM:form->(form)list->bool)
          ((Atom:(char)list->form) (a:(char)list))
          (w:(form)list)))
    ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
     (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form),
     (\(a:(char)list) (w:form->bool).
          (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
          (Atom:(char)list->form) (a:(char)list) IN (w:form->bool)))
    (\(w1:(form)list) (w2:form->bool).
         (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
         (w1:(form)list) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
              ==> (q:form) SUBSENTENCE (p:form)) /\
         (w2:form->bool) IN
         (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
         (set_of_list:(form)list->form->bool) (w1:(form)list) =
         (w2:form->bool)) [1]
proof
  let p be form;
  (((!) :((form->bool)->bool)->bool)
   (\(w2 :form->bool).
    (((!) :((form)list->bool)->bool)
     (\(w1 :(form)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
           (w1 :(form)list)))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((==>) :bool->bool->bool)
               (((MEM :form->(form)list->bool) (q :form))
                (w1 :(form)list)))
              ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :(form->bool)->((form->bool)->bool)->bool)
              (w2 :form->bool))
             ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
           ((((=) :(form->bool)->(form->bool)->bool)
             ((set_of_list :(form)list->form->bool) (w1 :(form)list)))
            (w2 :form->bool))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(form)list->((form)list->bool)->bool)
           (w1 :(form)list))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list))))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :(form->bool)->((form->bool)->bool)->bool)
            (w2 :form->bool))
           ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
         ((((/\) :bool->bool->bool)
           (((!) :((char)list->bool)->bool)
            (\(a :(char)list).
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((SUBFORMULA) :form->form->bool)
                   ((Atom :(char)list->form) (a :(char)list)))
                  (p :form)))
                (((MEM :form->(form)list->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (w1 :(form)list))))
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (p :form)))
               ((((IN) :form->(form->bool)->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w2 :form->bool)))))))
          ((((/\) :bool->bool->bool)
            (((!) :((form)list->bool)->bool)
             (\(w1' :(form)list).
              ((((==>) :bool->bool->bool)
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (w1 :(form)list)) (w1' :(form)list)))
               (((?) :((form->bool)->bool)->bool)
                (\(w2' :form->bool).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                     (w2' :form->bool))
                    ((GL_STDWORLDS :form->(form->bool)->bool)
                     (p :form))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (w1' :(form)list)))
                     ((((/\) :bool->bool->bool)
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (w1' :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                          (w2' :form->bool))
                         ((GL_STDWORLDS :form->(form->bool)->bool)
                          (p :form))))
                       ((((=) :(form->bool)->(form->bool)->bool)
                         ((set_of_list :(form)list->form->bool)
                          (w1' :(form)list))) (w2' :form->bool))))))
                   ((((GL_STDREL :form->(form->bool)->(form->bool)->bool)
                      (p :form)) (w2 :form->bool)) (w2' :form->bool))))))))))
           (((!) :((form->bool)->bool)->bool)
            (\(w2' :form->bool).
             ((((==>) :bool->bool->bool)
               ((((GL_STDREL :form->(form->bool)->(form->bool)->bool)
                  (p :form)) (w2 :form->bool)) (w2' :form->bool)))
              (((?) :((form)list->bool)->bool)
               (\(w1' :(form)list).
                ((((/\) :bool->bool->bool)
                  ((((IN) :(form)list->((form)list->bool)->bool)
                    (w1' :(form)list))
                   ((GSPEC :((form)list->bool)->(form)list->bool)
                    (\(v :(form)list).
                     (((?) :((form)list->bool)->bool)
                      (\(M :(form)list).
                       ((((SETSPEC :(form)list->bool->(form)list->bool)
                          (v :(form)list))
                         ((((/\) :bool->bool->bool)
                           (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                             (p :form)) (M :(form)list)))
                          (((!) :(form->bool)->bool)
                           (\(q :form).
                            ((((==>) :bool->bool->bool)
                              (((MEM :form->(form)list->bool)
                                (q :form)) (M :(form)list)))
                             ((((SUBSENTENCE) :form->form->bool)
                               (q :form)) (p :form)))))))
                        (M :(form)list))))))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (w1' :(form)list)))
                    ((((/\) :bool->bool->bool)
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (w1' :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                         (w2' :form->bool))
                        ((GL_STDWORLDS :form->(form->bool)->bool)
                         (p :form))))
                      ((((=) :(form->bool)->(form->bool)->bool)
                        ((set_of_list :(form)list->form->bool)
                         (w1' :(form)list))) (w2' :form->bool))))))
                  ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                     (p :form)) (w1 :(form)list)) (w1' :(form)list)))))))))))))))))) [2]
  proof
    let w2 be form->bool;
    let w1 be (form)list;
    ((((==>) :bool->bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool)
    ((set_of_list :(form)list->form->bool) (w1 :(form)list)))
    (w2 :form->bool)))
    ((((==>) :bool->bool->bool)
    ((((IN) :(form->bool)->((form->bool)->bool)->bool) (w2 :form->bool))
    ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
    ((((==>) :bool->bool->bool)
    (((!) :(form->bool)->bool)
    (\(q :form).
    ((((==>) :bool->bool->bool)
    (((MEM :form->(form)list->bool) (q :form)) (w1 :(form)list)))
    ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form))))))
    ((((==>) :bool->bool->bool)
    (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
    (w1 :(form)list)))
    ((((/\) :bool->bool->bool)
    ((((IN) :(form)list->((form)list->bool)->bool) (w1 :(form)list))
    ((GSPEC :((form)list->bool)->(form)list->bool)
    (\(v :(form)list).
    (((?) :((form)list->bool)->bool)
    (\(M :(form)list).
     ((((SETSPEC :(form)list->bool->(form)list->bool) (v :(form)list))
       ((((/\) :bool->bool->bool)
         (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
          (M :(form)list)))
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            (((MEM :form->(form)list->bool) (q :form)) (M :(form)list)))
           ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form)))))))
      (M :(form)list))))))))
    ((((/\) :bool->bool->bool)
    ((((IN) :(form->bool)->((form->bool)->bool)->bool) (w2 :form->bool))
    ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
    ((((/\) :bool->bool->bool)
    (((!) :((char)list->bool)->bool)
    (\(a :(char)list).
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((SUBFORMULA) :form->form->bool)
          ((Atom :(char)list->form) (a :(char)list))) (p :form)))
       (((MEM :form->(form)list->bool)
         ((Atom :(char)list->form) (a :(char)list))) (w1 :(form)list))))
     ((((/\) :bool->bool->bool)
       ((((SUBFORMULA) :form->form->bool)
         ((Atom :(char)list->form) (a :(char)list))) (p :form)))
      ((((IN) :form->(form->bool)->bool)
        ((Atom :(char)list->form) (a :(char)list))) (w2 :form->bool)))))))
    ((((/\) :bool->bool->bool)
    (((!) :((form)list->bool)->bool)
    (\(w1' :(form)list).
     ((((==>) :bool->bool->bool)
       ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
          (p :form)) (w1 :(form)list)) (w1' :(form)list)))
      (((?) :((form->bool)->bool)->bool)
       (\(w2' :form->bool).
        ((((/\) :bool->bool->bool)
          ((((IN) :(form->bool)->((form->bool)->bool)->bool)
            (w2' :form->bool))
           ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
              (w1' :(form)list)))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((==>) :bool->bool->bool)
                  (((MEM :form->(form)list->bool) (q :form))
                   (w1' :(form)list)))
                 ((((SUBSENTENCE) :form->form->bool) (q :form))
                  (p :form))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                 (w2' :form->bool))
                ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
              ((((=) :(form->bool)->(form->bool)->bool)
                ((set_of_list :(form)list->form->bool)
                 (w1' :(form)list))) (w2' :form->bool))))))
          ((((GL_STDREL :form->(form->bool)->(form->bool)->bool)
             (p :form)) (w2 :form->bool)) (w2' :form->bool))))))))))
    (((!) :((form->bool)->bool)->bool)
    (\(w2' :form->bool).
    ((((==>) :bool->bool->bool)
      ((((GL_STDREL :form->(form->bool)->(form->bool)->bool) (p :form))
        (w2 :form->bool)) (w2' :form->bool)))
     (((?) :((form)list->bool)->bool)
      (\(w1' :(form)list).
       ((((/\) :bool->bool->bool)
         ((((IN) :(form)list->((form)list->bool)->bool)
           (w1' :(form)list))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list))))))))
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
             (w1' :(form)list)))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((==>) :bool->bool->bool)
                 (((MEM :form->(form)list->bool) (q :form))
                  (w1' :(form)list)))
                ((((SUBSENTENCE) :form->form->bool) (q :form))
                 (p :form))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                (w2' :form->bool))
               ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
             ((((=) :(form->bool)->(form->bool)->bool)
               ((set_of_list :(form)list->form->bool)
                (w1' :(form)list))) (w2' :form->bool))))))
         ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
            (p :form)) (w1 :(form)list)) (w1' :(form)list))))))))))))))))) [3]
    proof
      assume (set_of_list:(form)list->form->bool) (w1:(form)list) =
             (w2:form->bool) [4];
      assume (w2:form->bool) IN
             (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [5];
      assume !(q:form).
                 (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form) [6];
      assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (w1:(form)list) [7];
      !(a:(char)list).
          ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
           (MEM:form->(form)list->bool)
           ((Atom:(char)list->form) (a:(char)list))
           (w1:(form)list)) =
          ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
           (Atom:(char)list->form) (a:(char)list) IN (w2:form->bool)) [8]
      proof
        let a be (char)list;
        (set_of_list:(form)list->form->bool) (w1:(form)list) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form)
        ==> ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
             (MEM:form->(form)list->bool)
             ((Atom:(char)list->form) (a:(char)list))
             (w1:(form)list)) =
            ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
             (Atom:(char)list->form) (a:(char)list) IN
             (set_of_list:(form)list->form->bool) (w1:(form)list)) [9]
        proof
          assume (set_of_list:(form)list->form->bool) (w1:(form)list) IN
                 (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [IN_SET_OF_LIST]),7,6,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),7,6,5,4,9;
      !(u1:(form)list).
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
          (w1:(form)list)
          (u1:(form)list)
          ==> (?(w2':form->bool).
                   (w2':form->bool) IN
                   (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (u1:(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (u1:(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (w2':form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    (set_of_list:(form)list->form->bool)
                    (u1:(form)list) =
                    (w2':form->bool)) /\
                   (GL_STDREL:form->(form->bool)->(form->bool)->bool)
                   (p:form)
                   (w2:form->bool)
                   (w2':form->bool)) [11]
      proof
        let u1 be (form)list;
        assume (GL_STANDARD_REL:form->(form)list->(form)list->bool)
               (p:form)
               (w1:(form)list)
               (u1:(form)list) [12];
        (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (w1:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        (u1:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (!(B:form).
             (MEM:form->(form)list->bool) (Box (B:form))
             (w1:(form)list)
             ==> (MEM:form->(form)list->bool) (Box (B:form))
                 (u1:(form)list) /\
                 (MEM:form->(form)list->bool) (B:form) (u1:(form)list)) /\
        (?(E:form).
             (MEM:form->(form)list->bool) (Box (E:form))
             (u1:(form)list) /\
             (MEM:form->(form)list->bool) (Not Box (E:form))
             (w1:(form)list))
        ==> (set_of_list:(form)list->form->bool) (u1:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
            ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
             (u1:(form)list) /\
             (!(q:form).
                  (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
                  ==> (q:form) SUBSENTENCE (p:form)) /\
             (set_of_list:(form)list->form->bool) (u1:(form)list) IN
             (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
             (set_of_list:(form)list->form->bool) (u1:(form)list) =
             (set_of_list:(form)list->form->bool) (u1:(form)list)) /\
            (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
            (w2:form->bool)
            ((set_of_list:(form)list->form->bool) (u1:(form)list)) [13]
        proof
          assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (w1:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (w1:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                 (u1:(form)list) /\
                 (!(q:form).
                      (MEM:form->(form)list->bool) (q:form)
                      (u1:(form)list)
                      ==> (q:form) SUBSENTENCE (p:form)) /\
                 (!(B:form).
                      (MEM:form->(form)list->bool) (Box (B:form))
                      (w1:(form)list)
                      ==> (MEM:form->(form)list->bool) (Box (B:form))
                          (u1:(form)list) /\
                          (MEM:form->(form)list->bool) (B:form)
                          (u1:(form)list)) /\
                 (?(E:form).
                      (MEM:form->(form)list->bool) (Box (E:form))
                      (u1:(form)list) /\
                      (MEM:form->(form)list->bool) (Not Box (E:form))
                      (w1:(form)list)) [14];
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (u1:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "w1u1"; "hp"] (ASM_REWRITE_TAC []),7,6,5,4,12,14;
          (set_of_list:(form)list->form->bool) (u1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"; "hp"] 1 (MATCH_MP_TAC GL_STDWORLDS_RULES),7,6,5,4,12,14,15;
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (w1:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (u1:(form)list) /\
          (!(q:form).
               (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
               ==> (q:form) SUBSENTENCE (p:form)) /\
          (!(B:form).
               (MEM:form->(form)list->bool) (Box (B:form))
               (w1:(form)list)
               ==> (MEM:form->(form)list->bool) (Box (B:form))
                   (u1:(form)list) /\
                   (MEM:form->(form)list->bool) (B:form)
                   (u1:(form)list)) /\
          (?(E:form).
               (MEM:form->(form)list->bool) (Box (E:form))
               (u1:(form)list) /\
               (MEM:form->(form)list->bool) (Not Box (E:form))
               (w1:(form)list))
          ==> (GL_STANDARD_REL:form->(form)list->(form)list->bool)
              (p:form)
              (w1:(form)list)
              (u1:(form)list)
          ==> (set_of_list:(form)list->form->bool) (w1:(form)list) IN
              (GL_STDWORLDS:form->(form->bool)->bool) (p:form)
          ==> (GL_STDREL:form->(form->bool)->(form->bool)->bool)
              (p:form)
              ((set_of_list:(form)list->form->bool) (w1:(form)list))
              ((set_of_list:(form)list->form->bool) (u1:(form)list)) [17]
          proof
            assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (w1:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (w1:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                   (u1:(form)list) /\
                   (!(q:form).
                        (MEM:form->(form)list->bool) (q:form)
                        (u1:(form)list)
                        ==> (q:form) SUBSENTENCE (p:form)) /\
                   (!(B:form).
                        (MEM:form->(form)list->bool) (Box (B:form))
                        (w1:(form)list)
                        ==> (MEM:form->(form)list->bool) (Box (B:form))
                            (u1:(form)list) /\
                            (MEM:form->(form)list->bool) (B:form)
                            (u1:(form)list)) /\
                   (?(E:form).
                        (MEM:form->(form)list->bool) (Box (E:form))
                        (u1:(form)list) /\
                        (MEM:form->(form)list->bool) (Not Box (E:form))
                        (w1:(form)list)) [18];
            assume (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w1:(form)list)
                   (u1:(form)list) [19];
            assume (set_of_list:(form)list->form->bool) (w1:(form)list) IN
                   (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [20];
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; "w1u1"; "hp"] 1 (MATCH_MP_TAC GL_STDREL_RULES),7,6,20,19,18,19;
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
          (w2:form->bool)
          ((set_of_list:(form)list->form->bool) (u1:(form)list)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"; "hp"] 1 (FIRST_X_ASSUM SUBST_VAR_TAC),7,6,5,4,12,14,17;
          (set_of_list:(form)list->form->bool) (u1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
          (w2:form->bool)
          ((set_of_list:(form)list->form->bool) (u1:(form)list)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"; "hp"] 2 (CONJ_TAC),7,6,5,4,12,14,16,21;
          (set_of_list:(form)list->form->bool) (u1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          (set_of_list:(form)list->form->bool) (u1:(form)list) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
          (w2:form->bool)
          ((set_of_list:(form)list->form->bool) (u1:(form)list)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"; "hp"] 2 (CONJ_TAC),7,6,5,4,12,14,16,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"; "hp"] 1 (ASM_REWRITE_TAC []),7,6,5,4,12,14,23;
        (set_of_list:(form)list->form->bool) (u1:(form)list) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
        ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
         (u1:(form)list) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form) (u1:(form)list)
              ==> (q:form) SUBSENTENCE (p:form)) /\
         (set_of_list:(form)list->form->bool) (u1:(form)list) IN
         (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
         (set_of_list:(form)list->form->bool) (u1:(form)list) =
         (set_of_list:(form)list->form->bool) (u1:(form)list)) /\
        (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
        (w2:form->bool)
        ((set_of_list:(form)list->form->bool) (u1:(form)list)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"] 1 (HYP_TAC "w1u1 -> hp" (REWRITE_RULE [GL_STANDARD_REL])),7,6,5,4,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w1u1"] 1 (EXISTS_TAC (parse_term "set_of_list u1:form->bool")),7,6,5,4,12,24;
      !(w1':(form)list).
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
          (w1:(form)list)
          (w1':(form)list)
          ==> (?(w2':form->bool).
                   (w2':form->bool) IN
                   (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (w1':(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (w1':(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (w2':form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    (set_of_list:(form)list->form->bool)
                    (w1':(form)list) =
                    (w2':form->bool)) /\
                   (GL_STDREL:form->(form->bool)->(form->bool)->bool)
                   (p:form)
                   (w2:form->bool)
                   (w2':form->bool)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (INTRO_TAC "![u1]; w1u1"),7,6,5,4,11;
      !(u2:form->bool).
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
          (w2:form->bool)
          (u2:form->bool)
          ==> (?(w1':(form)list).
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (w1':(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (w1':(form)list)
                         ==> (q:form) SUBSENTENCE (p:form))) /\
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (w1':(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (w1':(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (u2:form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    (set_of_list:(form)list->form->bool)
                    (w1':(form)list) =
                    (u2:form->bool)) /\
                   (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w1:(form)list)
                   (w1':(form)list)) [26]
      proof
        let u2 be form->bool;
        assume (GL_STDREL:form->(form->bool)->(form->bool)->bool)
               (p:form)
               (w2:form->bool)
               (u2:form->bool) [27];
        !(y2:(form)list) (x2:(form)list).
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (x2:(form)list)
            (y2:(form)list)
            ==> (u2:form->bool) =
                (set_of_list:(form)list->form->bool) (y2:(form)list)
            ==> (w2:form->bool) =
                (set_of_list:(form)list->form->bool) (x2:(form)list)
            ==> (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     ((list_of_set:(form->bool)->(form)list)
                     (u2:form->bool))
                     ==> (q:form) SUBSENTENCE (p:form)) /\
                (set_of_list:(form)list->form->bool)
                ((list_of_set:(form->bool)->(form)list)
                (u2:form->bool)) =
                (u2:form->bool) /\
                (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                (p:form)
                (w1:(form)list)
                ((list_of_set:(form->bool)->(form)list)
                (u2:form->bool)) /\
                (u2:form->bool) IN
                (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                ((list_of_set:(form->bool)->(form)list)
                (u2:form->bool)) [28]
        proof
          let y2 x2 be (form)list;
          assume (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                 (p:form)
                 (x2:(form)list)
                 (y2:(form)list) [29];
          assume (u2:form->bool) =
                 (set_of_list:(form)list->form->bool) (y2:(form)list) [30];
          assume (w2:form->bool) =
                 (set_of_list:(form)list->form->bool) (x2:(form)list) [31];
          (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
          (x2:(form)list)
          (y2:(form)list)
          ==> (GL_STDREL:form->(form->bool)->(form->bool)->bool)
              (p:form)
              ((set_of_list:(form)list->form->bool) (x2:(form)list))
              ((set_of_list:(form)list->form->bool) (y2:(form)list))
          ==> (set_of_list:(form)list->form->bool) (w1:(form)list) =
              (set_of_list:(form)list->form->bool) (x2:(form)list)
          ==> (set_of_list:(form)list->form->bool) (x2:(form)list) IN
              (GL_STDWORLDS:form->(form->bool)->bool) (p:form)
          ==> (!(q:form).
                   (MEM:form->(form)list->bool) (q:form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((set_of_list:(form)list->form->bool)
                   (y2:(form)list)))
                   ==> (q:form) SUBSENTENCE (p:form)) /\
              (set_of_list:(form)list->form->bool)
              ((list_of_set:(form->bool)->(form)list)
              ((set_of_list:(form)list->form->bool) (y2:(form)list))) =
              (set_of_list:(form)list->form->bool) (y2:(form)list) /\
              (GL_STANDARD_REL:form->(form)list->(form)list->bool)
              (p:form)
              (w1:(form)list)
              ((list_of_set:(form->bool)->(form)list)
              ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
              (set_of_list:(form)list->form->bool) (y2:(form)list) IN
              (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
              (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
              ((list_of_set:(form->bool)->(form)list)
              ((set_of_list:(form)list->form->bool) (y2:(form)list))) [32]
          proof
            assume (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (x2:(form)list)
                   (y2:(form)list) [33];
            assume (GL_STDREL:form->(form->bool)->(form->bool)->bool)
                   (p:form)
                   ((set_of_list:(form)list->form->bool)
                   (x2:(form)list))
                   ((set_of_list:(form)list->form->bool)
                   (y2:(form)list)) [34];
            assume (set_of_list:(form)list->form->bool) (w1:(form)list) =
                   (set_of_list:(form)list->form->bool) (x2:(form)list) [35];
            assume (set_of_list:(form)list->form->bool) (x2:(form)list) IN
                   (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [36];
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (x2:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (x2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (y2:(form)list) /\
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (y2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (!(B:form).
                 (MEM:form->(form)list->bool) (Box (B:form))
                 (x2:(form)list)
                 ==> (MEM:form->(form)list->bool) (Box (B:form))
                     (y2:(form)list) /\
                     (MEM:form->(form)list->bool) (B:form)
                     (y2:(form)list)) /\
            (?(E:form).
                 (MEM:form->(form)list->bool) (Box (E:form))
                 (y2:(form)list) /\
                 (MEM:form->(form)list->bool) (Not Box (E:form))
                 (x2:(form)list))
            ==> (!(q:form).
                     (MEM:form->(form)list->bool) (q:form)
                     (y2:(form)list)
                     ==> (q:form) SUBSENTENCE (p:form)) [37]
            proof
              assume (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (x2:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (x2:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (y2:(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (y2:(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (!(B:form).
                          (MEM:form->(form)list->bool) (Box (B:form))
                          (x2:(form)list)
                          ==> (MEM:form->(form)list->bool)
                              (Box (B:form))
                              (y2:(form)list) /\
                              (MEM:form->(form)list->bool) (B:form)
                              (y2:(form)list)) /\
                     (?(E:form).
                          (MEM:form->(form)list->bool) (Box (E:form))
                          (y2:(form)list) /\
                          (MEM:form->(form)list->bool)
                          (Not Box (E:form))
                          (x2:(form)list)) [38];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "w2u2"; "x2y2"; "hp"] (ASM_REWRITE_TAC []),7,6,36,35,34,33,38;
            !(q:form).
                (MEM:form->(form)list->bool) (q:form) (y2:(form)list)
                ==> (q:form) SUBSENTENCE (p:form) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (HYP_TAC "x2y2 -> hp" (REWRITE_RULE [GL_STANDARD_REL])),7,6,36,35,34,33,37;
            (NOREPETITION:(form)list->bool) (w1:(form)list) [40]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "w2u2"; "x2y2"] (ASM_MESON_TAC [MAXIMAL_CONSISTENT]),7,6,36,35,34,33;
            (NOREPETITION:(form)list->bool) (w1:(form)list) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) =
            (set_of_list:(form)list->form->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [EXTENSION; IN_SET_OF_LIST; MEM_LIST_OF_SET; FINITE_SET_OF_LIST]),7,6,36,35,34,33,40;
            (NOREPETITION:(form)list->bool) (w1:(form)list) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) =
            (set_of_list:(form)list->form->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (NOREPETITION:(form)list->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [NOREPETITION_LIST_OF_SET; FINITE_SET_OF_LIST]),7,6,36,35,34,33,41;
            (set_of_list:(form)list->form->bool) (x2:(form)list) =
            (set_of_list:(form)list->form->bool) (w1:(form)list) /\
            (NOREPETITION:(form)list->bool) (w1:(form)list) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) =
            (set_of_list:(form)list->form->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (NOREPETITION:(form)list->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (x2:(form)list)
            (y2:(form)list) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (ASM_REWRITE_TAC []),7,6,36,35,34,33,42;
            ?(u2:(form)list).
                (set_of_list:(form)list->form->bool) (x2:(form)list) =
                (set_of_list:(form)list->form->bool) (w1:(form)list) /\
                (NOREPETITION:(form)list->bool) (w1:(form)list) /\
                (set_of_list:(form)list->form->bool) (u2:(form)list) =
                (set_of_list:(form)list->form->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (NOREPETITION:(form)list->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                (p:form)
                (x2:(form)list)
                (u2:(form)list) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (EXISTS_TAC (parse_term "y2:form list")),7,6,36,35,34,33,43;
            ?(u1:(form)list) (u2:(form)list).
                (set_of_list:(form)list->form->bool) (u1:(form)list) =
                (set_of_list:(form)list->form->bool) (w1:(form)list) /\
                (NOREPETITION:(form)list->bool) (w1:(form)list) /\
                (set_of_list:(form)list->form->bool) (u2:(form)list) =
                (set_of_list:(form)list->form->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (NOREPETITION:(form)list->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                (p:form)
                (u1:(form)list)
                (u2:(form)list) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (EXISTS_TAC (parse_term "x2:form list")),7,6,36,35,34,33,44;
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (w1:(form)list)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (MATCH_MP_TAC SET_OF_LIST_EQ_GL_STANDARD_REL),7,6,36,35,34,33,45;
            (set_of_list:(form)list->form->bool) (y2:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [47]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "w2u2"; "x2y2"] (ASM_MESON_TAC [GL_STDREL_IMP_GL_STDWORLDS]),7,6,36,35,34,33;
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (y2:(form)list) [48]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "w2u2"; "x2y2"] (ASM_MESON_TAC [GL_STANDARD_REL]),7,6,36,35,34,33;
            (set_of_list:(form)list->form->bool) (y2:(form)list) =
            (set_of_list:(form)list->form->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (y2:(form)list) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [EXTENSION; IN_SET_OF_LIST; MEM_LIST_OF_SET; FINITE_SET_OF_LIST]),7,6,36,35,34,33,48;
            (set_of_list:(form)list->form->bool) (y2:(form)list) =
            (set_of_list:(form)list->form->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (NOREPETITION:(form)list->bool)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            (y2:(form)list) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [NOREPETITION_LIST_OF_SET; FINITE_SET_OF_LIST]),7,6,36,35,34,33,49;
            ?(X:(form)list).
                (set_of_list:(form)list->form->bool) (X:(form)list) =
                (set_of_list:(form)list->form->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (NOREPETITION:(form)list->bool)
                ((list_of_set:(form->bool)->(form)list)
                ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
                (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
                (X:(form)list) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (EXISTS_TAC (parse_term "y2:form list")),7,6,36,35,34,33,50;
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (MATCH_MP_TAC SET_OF_LIST_EQ_MAXIMAL_CONSISTENT),7,6,36,35,34,33,51;
            (set_of_list:(form)list->form->bool) (y2:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 2 (CONJ_TAC),7,6,36,35,34,33,47,52;
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (w1:(form)list)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 2 (CONJ_TAC),7,6,36,35,34,33,46,53;
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form) (y2:(form)list)
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (w1:(form)list)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 2 (CONJ_TAC),7,6,36,35,34,33,39,54;
            (!(q:form).
                 (MEM:form->(form)list->bool) (q:form)
                 ((list_of_set:(form->bool)->(form)list)
                 ((set_of_list:(form)list->form->bool) (y2:(form)list)))
                 ==> (q:form) SUBSENTENCE (p:form)) /\
            (GL_STANDARD_REL:form->(form)list->(form)list->bool)
            (p:form)
            (w1:(form)list)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) /\
            (set_of_list:(form)list->form->bool) (y2:(form)list) IN
            (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
            (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list)
            ((set_of_list:(form)list->form->bool) (y2:(form)list))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [MEM_LIST_OF_SET; FINITE_SET_OF_LIST; IN_SET_OF_LIST]),7,6,36,35,34,33,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2y2"] 1 (SIMP_TAC [SET_OF_LIST_OF_SET; FINITE_SET_OF_LIST]),7,6,36,35,34,33,56;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"; "x2"; "y2"; "x2y2"] 1 (REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)),7,6,5,4,27,31,30,29,32;
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form)
             ((list_of_set:(form->bool)->(form)list) (u2:form->bool))
             ==> (q:form) SUBSENTENCE (p:form)) /\
        (set_of_list:(form)list->form->bool)
        ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) =
        (u2:form->bool) /\
        (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
        (w1:(form)list)
        ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) /\
        (u2:form->bool) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
        (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
        ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"] 1 (HYP_TAC "w2u2 -> @x2 y2. x2 y2 x2y2" (REWRITE_RULE [GL_STDREL_CASES])),7,6,5,4,27,28;
        ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
         ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form)
              ((list_of_set:(form->bool)->(form)list) (u2:form->bool))
              ==> (q:form) SUBSENTENCE (p:form))) /\
        ((MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
         ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) /\
         (!(q:form).
              (MEM:form->(form)list->bool) (q:form)
              ((list_of_set:(form->bool)->(form)list) (u2:form->bool))
              ==> (q:form) SUBSENTENCE (p:form)) /\
         (u2:form->bool) IN
         (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
         (set_of_list:(form)list->form->bool)
         ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) =
         (u2:form->bool)) /\
        (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form)
        (w1:(form)list)
        ((list_of_set:(form->bool)->(form)list) (u2:form->bool)) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"] 1 (REWRITE_TAC [CONJ_ACI]),7,6,5,4,27,57;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "w2u2"] 1 (EXISTS_TAC (parse_term "list_of_set u2:form list")),7,6,5,4,27,58;
      !(w2':form->bool).
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
          (w2:form->bool)
          (w2':form->bool)
          ==> (?(w1':(form)list).
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (w1':(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (w1':(form)list)
                         ==> (q:form) SUBSENTENCE (p:form))) /\
                   ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                    (p:form)
                    (w1':(form)list) /\
                    (!(q:form).
                         (MEM:form->(form)list->bool) (q:form)
                         (w1':(form)list)
                         ==> (q:form) SUBSENTENCE (p:form)) /\
                    (w2':form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    (set_of_list:(form)list->form->bool)
                    (w1':(form)list) =
                    (w2':form->bool)) /\
                   (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                   (p:form)
                   (w1:(form)list)
                   (w1':(form)list)) [59]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (INTRO_TAC "![u2]; w2u2"),7,6,5,4,26;
      (!(w1':(form)list).
           (GL_STANDARD_REL:form->(form)list->(form)list->bool)
           (p:form)
           (w1:(form)list)
           (w1':(form)list)
           ==> (?(w2':form->bool).
                    (w2':form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (w2':form->bool) IN
                     (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                     (set_of_list:(form)list->form->bool)
                     (w1':(form)list) =
                     (w2':form->bool)) /\
                    (GL_STDREL:form->(form->bool)->(form->bool)->bool)
                    (p:form)
                    (w2:form->bool)
                    (w2':form->bool))) /\
      (!(w2':form->bool).
           (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
           (w2:form->bool)
           (w2':form->bool)
           ==> (?(w1':(form)list).
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form))) /\
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (w2':form->bool) IN
                     (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                     (set_of_list:(form)list->form->bool)
                     (w1':(form)list) =
                     (w2':form->bool)) /\
                    (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                    (p:form)
                    (w1:(form)list)
                    (w1':(form)list))) [60]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,25,59;
      (!(a:(char)list).
           ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (MEM:form->(form)list->bool)
            ((Atom:(char)list->form) (a:(char)list))
            (w1:(form)list)) =
           ((Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (Atom:(char)list->form) (a:(char)list) IN (w2:form->bool))) /\
      (!(w1':(form)list).
           (GL_STANDARD_REL:form->(form)list->(form)list->bool)
           (p:form)
           (w1:(form)list)
           (w1':(form)list)
           ==> (?(w2':form->bool).
                    (w2':form->bool) IN
                    (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (w2':form->bool) IN
                     (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                     (set_of_list:(form)list->form->bool)
                     (w1':(form)list) =
                     (w2':form->bool)) /\
                    (GL_STDREL:form->(form->bool)->(form->bool)->bool)
                    (p:form)
                    (w2:form->bool)
                    (w2':form->bool))) /\
      (!(w2':form->bool).
           (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form)
           (w2:form->bool)
           (w2':form->bool)
           ==> (?(w1':(form)list).
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form))) /\
                    ((MAXIMAL_CONSISTENT:form->(form)list->bool)
                     (p:form)
                     (w1':(form)list) /\
                     (!(q:form).
                          (MEM:form->(form)list->bool) (q:form)
                          (w1':(form)list)
                          ==> (q:form) SUBSENTENCE (p:form)) /\
                     (w2':form->bool) IN
                     (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
                     (set_of_list:(form)list->form->bool)
                     (w1':(form)list) =
                     (w2':form->bool)) /\
                    (GL_STANDARD_REL:form->(form)list->(form)list->bool)
                    (p:form)
                    (w1:(form)list)
                    (w1':(form)list))) [61]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,8,60;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),7,6,5,4,61;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (((!) :((form)list->bool)->bool)
   (\(w1 :(form)list).
    (((!) :((form->bool)->bool)->bool)
     (\(w2 :form->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((MAXIMAL_CONSISTENT :form->(form)list->bool) (p :form))
           (w1 :(form)list)))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((==>) :bool->bool->bool)
               (((MEM :form->(form)list->bool) (q :form))
                (w1 :(form)list)))
              ((((SUBSENTENCE) :form->form->bool) (q :form)) (p :form))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :(form->bool)->((form->bool)->bool)->bool)
              (w2 :form->bool))
             ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
           ((((=) :(form->bool)->(form->bool)->bool)
             ((set_of_list :(form)list->form->bool) (w1 :(form)list)))
            (w2 :form->bool))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(form)list->((form)list->bool)->bool)
           (w1 :(form)list))
          ((GSPEC :((form)list->bool)->(form)list->bool)
           (\(v :(form)list).
            (((?) :((form)list->bool)->bool)
             (\(M :(form)list).
              ((((SETSPEC :(form)list->bool->(form)list->bool)
                 (v :(form)list))
                ((((/\) :bool->bool->bool)
                  (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                    (p :form)) (M :(form)list)))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((==>) :bool->bool->bool)
                     (((MEM :form->(form)list->bool) (q :form))
                      (M :(form)list)))
                    ((((SUBSENTENCE) :form->form->bool) (q :form))
                     (p :form))))))) (M :(form)list))))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :(form->bool)->((form->bool)->bool)->bool)
            (w2 :form->bool))
           ((GL_STDWORLDS :form->(form->bool)->bool) (p :form))))
         ((((/\) :bool->bool->bool)
           (((!) :((char)list->bool)->bool)
            (\(a :(char)list).
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((SUBFORMULA) :form->form->bool)
                   ((Atom :(char)list->form) (a :(char)list)))
                  (p :form)))
                (((MEM :form->(form)list->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (w1 :(form)list))))
              ((((/\) :bool->bool->bool)
                ((((SUBFORMULA) :form->form->bool)
                  ((Atom :(char)list->form) (a :(char)list)))
                 (p :form)))
               ((((IN) :form->(form->bool)->bool)
                 ((Atom :(char)list->form) (a :(char)list)))
                (w2 :form->bool)))))))
          ((((/\) :bool->bool->bool)
            (((!) :((form)list->bool)->bool)
             (\(w1' :(form)list).
              ((((==>) :bool->bool->bool)
                ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                   (p :form)) (w1 :(form)list)) (w1' :(form)list)))
               (((?) :((form->bool)->bool)->bool)
                (\(w2' :form->bool).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                     (w2' :form->bool))
                    ((GL_STDWORLDS :form->(form->bool)->bool)
                     (p :form))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                        (p :form)) (w1' :(form)list)))
                     ((((/\) :bool->bool->bool)
                       (((!) :(form->bool)->bool)
                        (\(q :form).
                         ((((==>) :bool->bool->bool)
                           (((MEM :form->(form)list->bool) (q :form))
                            (w1' :(form)list)))
                          ((((SUBSENTENCE) :form->form->bool)
                            (q :form)) (p :form))))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                          (w2' :form->bool))
                         ((GL_STDWORLDS :form->(form->bool)->bool)
                          (p :form))))
                       ((((=) :(form->bool)->(form->bool)->bool)
                         ((set_of_list :(form)list->form->bool)
                          (w1' :(form)list))) (w2' :form->bool))))))
                   ((((GL_STDREL :form->(form->bool)->(form->bool)->bool)
                      (p :form)) (w2 :form->bool)) (w2' :form->bool))))))))))
           (((!) :((form->bool)->bool)->bool)
            (\(w2' :form->bool).
             ((((==>) :bool->bool->bool)
               ((((GL_STDREL :form->(form->bool)->(form->bool)->bool)
                  (p :form)) (w2 :form->bool)) (w2' :form->bool)))
              (((?) :((form)list->bool)->bool)
               (\(w1' :(form)list).
                ((((/\) :bool->bool->bool)
                  ((((IN) :(form)list->((form)list->bool)->bool)
                    (w1' :(form)list))
                   ((GSPEC :((form)list->bool)->(form)list->bool)
                    (\(v :(form)list).
                     (((?) :((form)list->bool)->bool)
                      (\(M :(form)list).
                       ((((SETSPEC :(form)list->bool->(form)list->bool)
                          (v :(form)list))
                         ((((/\) :bool->bool->bool)
                           (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                             (p :form)) (M :(form)list)))
                          (((!) :(form->bool)->bool)
                           (\(q :form).
                            ((((==>) :bool->bool->bool)
                              (((MEM :form->(form)list->bool)
                                (q :form)) (M :(form)list)))
                             ((((SUBSENTENCE) :form->form->bool)
                               (q :form)) (p :form)))))))
                        (M :(form)list))))))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((MAXIMAL_CONSISTENT :form->(form)list->bool)
                       (p :form)) (w1' :(form)list)))
                    ((((/\) :bool->bool->bool)
                      (((!) :(form->bool)->bool)
                       (\(q :form).
                        ((((==>) :bool->bool->bool)
                          (((MEM :form->(form)list->bool) (q :form))
                           (w1' :(form)list)))
                         ((((SUBSENTENCE) :form->form->bool) (q :form))
                          (p :form))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                         (w2' :form->bool))
                        ((GL_STDWORLDS :form->(form->bool)->bool)
                         (p :form))))
                      ((((=) :(form->bool)->(form->bool)->bool)
                        ((set_of_list :(form)list->form->bool)
                         (w1' :(form)list))) (w2' :form->bool))))))
                  ((((GL_STANDARD_REL :form->(form)list->(form)list->bool)
                     (p :form)) (w1 :(form)list)) (w1' :(form)list)))))))))))))))))) [62]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BISIMIMULATION]),62;
|miz}));;

let GL_COUNTERMODEL_FINITE_SETS = Miz3_inline.prove
 (`!p. ~(|-- p) ==> ~holds_in (GL_STDWORLDS p, GL_STDREL p) p`,
  ("@binding:GL/completeness.ml:1052:4:GL_COUNTERMODEL_FINITE_SETS:0", {miz|!(p:form).
    ~(|-- :form->bool) (p:form)
    ==> ~(holds_in:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->form->bool)
         ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
         (p:form) [1]
proof
  let p be form;
  assume ~(|-- :form->bool) (p:form) [2];
  !(M:(form)list).
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form))
      ==> (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list)
      ==> (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
          (M:(form)list)
      ==> ~(holds_in:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->form->bool)
           ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
            (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
           (p:form) [3]
  proof
    let M be (form)list;
    assume !(q:form).
               (MEM:form->(form)list->bool) (q:form) (M:(form)list)
               ==> (q:form) SUBSENTENCE (p:form) [4];
    assume (MEM:form->(form)list->bool) (Not (p:form)) (M:(form)list) [5];
    assume (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (M:(form)list) [6];
    ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
     ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                        (p:form)
                        (M:(form)list) /\
                        (!(q:form).
                             (MEM:form->(form)list->bool) (q:form)
                             (M:(form)list)
                             ==> (q:form) SUBSENTENCE (p:form))},
      (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
     (\(a:(char)list) (w:(form)list).
          (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
          (MEM:form->(form)list->bool)
          ((Atom:(char)list->form) (a:(char)list))
          (w:(form)list))
     (p:form)
     (M:(form)list)
    ==> (?(V:(char)list->(form->bool)->bool) (w:form->bool).
             (w:form->bool) IN
             (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
             ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
              ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
               (GL_STDREL:form->(form->bool)->(form->bool)->bool)
               (p:form))
              (V:(char)list->(form->bool)->bool)
              (p:form)
              (w:form->bool)) [7]
    proof
      assume ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
              ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                                 (p:form)
                                 (M:(form)list) /\
                                 (!(q:form).
                                      (MEM:form->(form)list->bool)
                                      (q:form)
                                      (M:(form)list)
                                      ==> (q:form) SUBSENTENCE (p:form))},
               (GL_STANDARD_REL:form->(form)list->(form)list->bool)
               (p:form))
              (\(a:(char)list) (w:(form)list).
                   (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                   (p:form) /\
                   (MEM:form->(form)list->bool)
                   ((Atom:(char)list->form) (a:(char)list))
                   (w:(form)list))
              (p:form)
              (M:(form)list) [8];
      (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
      (M:(form)list) /\
      (!(q:form).
           (MEM:form->(form)list->bool) (q:form) (M:(form)list)
           ==> (q:form) SUBSENTENCE (p:form)) [9]
        by MIZ3_HOL_CONTEXT ["p"; "max"; "mem"; "subf"; "hp"] (ASM_REWRITE_TAC []),2,6,5,4,8;
      (set_of_list:(form)list->form->bool) (M:(form)list) IN
      (GL_STDWORLDS:form->(form->bool)->bool) (p:form) [10]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"; "hp"] 1 (MATCH_MP_TAC GL_STDWORLDS_RULES),2,6,5,4,8,9;
      (BISIMIMULATION:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->((form->bool)->bool)#((form->bool)->(form->bool)->bool)#((char)list->(form->bool)->bool)->((form)list->(form->bool)->bool)->bool)
      ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                         (p:form)
                         (M:(form)list) /\
                         (!(q:form).
                              (MEM:form->(form)list->bool) (q:form)
                              (M:(form)list)
                              ==> (q:form) SUBSENTENCE (p:form))},
       (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form),
       (\(a:(char)list) (w:(form)list).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (MEM:form->(form)list->bool)
            ((Atom:(char)list->form) (a:(char)list))
            (w:(form)list)))
      ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
       (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form),
       (\(a:(char)list) (w:form->bool).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (Atom:(char)list->form) (a:(char)list) IN (w:form->bool)))
      (\(w1:(form)list) (w2:form->bool).
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w1:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (w2:form->bool) IN
           (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
           (set_of_list:(form)list->form->bool) (w1:(form)list) =
           (w2:form->bool)) /\
      (\(w1:(form)list) (w2:form->bool).
           (MAXIMAL_CONSISTENT:form->(form)list->bool) (p:form)
           (w1:(form)list) /\
           (!(q:form).
                (MEM:form->(form)list->bool) (q:form) (w1:(form)list)
                ==> (q:form) SUBSENTENCE (p:form)) /\
           (w2:form->bool) IN
           (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
           (set_of_list:(form)list->form->bool) (w1:(form)list) =
           (w2:form->bool))
      (M:(form)list)
      ((set_of_list:(form)list->form->bool) (M:(form)list)) [11]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (ASM_REWRITE_TAC [BISIMIMULATION_SET_OF_LIST])),2,6,5,4,10;
      ?(Z:(form)list->(form->bool)->bool).
          (BISIMIMULATION:((form)list->bool)#((form)list->(form)list->bool)#((char)list->(form)list->bool)->((form->bool)->bool)#((form->bool)->(form->bool)->bool)#((char)list->(form->bool)->bool)->((form)list->(form->bool)->bool)->bool)
          ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                             (p:form)
                             (M:(form)list) /\
                             (!(q:form).
                                  (MEM:form->(form)list->bool) (q:form)
                                  (M:(form)list)
                                  ==> (q:form) SUBSENTENCE (p:form))},
           (GL_STANDARD_REL:form->(form)list->(form)list->bool)
           (p:form),
           (\(a:(char)list) (w:(form)list).
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (MEM:form->(form)list->bool)
                ((Atom:(char)list->form) (a:(char)list))
                (w:(form)list)))
          ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
           (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form),
           (\(a:(char)list) (w:form->bool).
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (Atom:(char)list->form) (a:(char)list) IN
                (w:form->bool)))
          (Z:(form)list->(form->bool)->bool) /\
          (Z:(form)list->(form->bool)->bool) (M:(form)list)
          ((set_of_list:(form)list->form->bool) (M:(form)list)) [12]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (EXISTS_TAC
  (parse_term
     "(\\w1 w2.\n          MAXIMAL_CONSISTENT p w1 /\\\n          (!q. MEM q w1 ==> q SUBSENTENCE p) /\\\n          w2 IN GL_STDWORLDS p /\\\n          set_of_list w1 = w2)")),2,6,5,4,11;
      (holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
      ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                         (p:form)
                         (M:(form)list) /\
                         (!(q:form).
                              (MEM:form->(form)list->bool) (q:form)
                              (M:(form)list)
                              ==> (q:form) SUBSENTENCE (p:form))},
       (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
      (\(a:(char)list) (w:(form)list).
           (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
           (MEM:form->(form)list->bool)
           ((Atom:(char)list->form) (a:(char)list))
           (w:(form)list))
      (p:form)
      (M:(form)list) =
      (holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
      ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
       (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
      (\(a:(char)list) (w:form->bool).
           (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
           (Atom:(char)list->form) (a:(char)list) IN (w:form->bool))
      (p:form)
      ((set_of_list:(form)list->form->bool) (M:(form)list)) [13]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (MATCH_MP_TAC BISIMIMULATION_HOLDS),2,6,5,4,12;
      ~(holds:((form)list->bool)#((form)list->(form)list->bool)->((char)list->(form)list->bool)->form->(form)list->bool)
       ({(M:(form)list) | (MAXIMAL_CONSISTENT:form->(form)list->bool)
                          (p:form)
                          (M:(form)list) /\
                          (!(q:form).
                               (MEM:form->(form)list->bool) (q:form)
                               (M:(form)list)
                               ==> (q:form) SUBSENTENCE (p:form))},
        (GL_STANDARD_REL:form->(form)list->(form)list->bool) (p:form))
       (\(a:(char)list) (w:(form)list).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (MEM:form->(form)list->bool)
            ((Atom:(char)list->form) (a:(char)list))
            (w:(form)list))
       (p:form)
       (M:(form)list)
      ==> ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
           ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
            (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
           (\(a:(char)list) (w:form->bool).
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (Atom:(char)list->form) (a:(char)list) IN
                (w:form->bool))
           (p:form)
           ((set_of_list:(form)list->form->bool) (M:(form)list)) [14]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (MATCH_MP_TAC (MESON [] (parse_term "(p <=> q) ==> (~p ==> ~q)"))),2,6,5,4,13;
      ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
       ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
        (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
       (\(a:(char)list) (w:form->bool).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (Atom:(char)list->form) (a:(char)list) IN (w:form->bool))
       (p:form)
       ((set_of_list:(form)list->form->bool) (M:(form)list)) [15]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"; "hp"] 1 (REMOVE_THEN "hp" MP_TAC),2,6,5,4,8,14;
      (set_of_list:(form)list->form->bool) (M:(form)list) IN
      (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
      ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
       ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
        (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
       (\(a:(char)list) (w:form->bool).
            (Atom:(char)list->form) (a:(char)list) SUBFORMULA (p:form) /\
            (Atom:(char)list->form) (a:(char)list) IN (w:form->bool))
       (p:form)
       ((set_of_list:(form)list->form->bool) (M:(form)list)) [16]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"; "hp"] 2 (CONJ_TAC),2,6,5,4,8,10,15;
      ?(w:form->bool).
          (w:form->bool) IN
          (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
          ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
           ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
            (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
           (\(a:(char)list) (w:form->bool).
                (Atom:(char)list->form) (a:(char)list) SUBFORMULA
                (p:form) /\
                (Atom:(char)list->form) (a:(char)list) IN
                (w:form->bool))
           (p:form)
           (w:form->bool) [17]
        by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"; "hp"] 1 (EXISTS_TAC (parse_term "set_of_list M:form->bool")),2,6,5,4,8,16;
    qed
      by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"; "hp"] 1 (EXISTS_TAC (parse_term "\\a w. Atom a SUBFORMULA p /\\ Atom a IN w")),2,6,5,4,8,17;
    ?(V:(char)list->(form->bool)->bool) (w:form->bool).
        (w:form->bool) IN
        (GL_STDWORLDS:form->(form->bool)->bool) (p:form) /\
        ~(holds:((form->bool)->bool)#((form->bool)->(form->bool)->bool)->((char)list->(form->bool)->bool)->form->(form->bool)->bool)
         ((GL_STDWORLDS:form->(form->bool)->bool) (p:form),
          (GL_STDREL:form->(form->bool)->(form->bool)->bool) (p:form))
         (V:(char)list->(form->bool)->bool)
         (p:form)
         (w:form->bool) [18] by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (ASSUM_LIST
  ((o)
     ((o) ((o) (LABEL_TAC "hp") (MATCH_MP GL_COUNTERMODEL)) (end_itlist CONJ))
     rev)),2,6,5,4,7;
  qed
    by MIZ3_HOL_BRANCHES ["p"; "max"; "mem"; "subf"] 1 (REWRITE_TAC [holds_in; NOT_FORALL_THM; NOT_IMP]),2,6,5,4,18;
qed
  by MIZ3_HOL_BRANCHES ["p"] 1 (DESTRUCT_TAC "@M. max mem subf"
  (MATCH_MP NONEMPTY_MAXIMAL_CONSISTENT (ASSUME (parse_term "~ |-- p")))),2,3;
|miz}));;

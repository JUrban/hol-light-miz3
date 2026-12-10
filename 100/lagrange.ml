(* ========================================================================= *)
(* Very trivial group theory, just to reach Lagrange theorem.                *)
(* NB: "Library/grouptheory.ml" has a more serious development of groups.    *)
(* ========================================================================= *)

loadt "Library/prime.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition of what a group is.                                            *)
(* ------------------------------------------------------------------------- *)

let group = new_definition
  `group(g,( ** ),i,(e:A)) <=>
    (e IN g) /\ (!x. x IN g ==> i(x) IN g) /\
    (!x y. x IN g /\ y IN g ==> (x ** y) IN g) /\
    (!x y z. x IN g /\ y IN g /\ z IN g ==> (x ** (y ** z) = (x ** y) ** z)) /\
    (!x. x IN g ==> (x ** e = x) /\ (e ** x = x)) /\
    (!x. x IN g ==> (x ** i(x) = e) /\ (i(x) ** x = e))`;;

(* ------------------------------------------------------------------------- *)
(* Notion of a subgroup.                                                     *)
(* ------------------------------------------------------------------------- *)

let subgroup = new_definition
  `subgroup h (g,( ** ),i,(e:A)) <=> h SUBSET g /\ group(h,( ** ),i,e)`;;

(* ------------------------------------------------------------------------- *)
(* Lagrange theorem, introducing the coset representatives.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_LAGRANGE_COSETS = Miz3_inline.prove
 (`!g h ( ** ) i e.
        group (g,( ** ),i,e:A) /\ subgroup h (g,( ** ),i,e) /\ FINITE g
        ==> ?q. (CARD(g) = CARD(q) * CARD(h)) /\
                (!b. b IN g ==> ?a x. a IN q /\ x IN h /\ (b = a ** x))`,
  ("@binding:100/lagrange.ml:31:4:GROUP_LAGRANGE_COSETS:0", {miz|!(g:A->bool) 
    (h:A->bool) 
    (v:A->A->A) 
    (i:A->A) 
    (e:A).
    (group:(A->bool)#(A->A->A)#(A->A)#A->bool)
    ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
    (subgroup:(A->bool)->(A->bool)#(A->A->A)#(A->A)#A->bool)
    (h:A->bool)
    ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
    (FINITE:(A->bool)->bool) (g:A->bool)
    ==> (?(q:A->bool).
         (CARD:(A->bool)->num) (g:A->bool) =
         (CARD:(A->bool)->num) (q:A->bool) *
         (CARD:(A->bool)->num) (h:A->bool) /\
         (!(b:A).
         (b:A) IN (g:A->bool)
         ==> 
         (?(a:A) 
         (x:A).
         (a:A) IN (q:A->bool) /\
         (x:A) IN (h:A->bool) /\
         (b:A) = (v:A->A->A) (a:A) (x:A)))) [1]
proof
  !(i:A->A) 
      (e:A) 
      (g:A->bool) 
      (h:A->bool) 
      (v:A->A->A).
      (group:(A->bool)#(A->A->A)#(A->A)#A->bool)
      ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
      (subgroup:(A->bool)->(A->bool)#(A->A->A)#(A->A)#A->bool)
      (h:A->bool)
      ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
      (FINITE:(A->bool)->bool) (g:A->bool)
      ==> (?(q:A->bool).
           (CARD:(A->bool)->num) (g:A->bool) =
           (CARD:(A->bool)->num) (q:A->bool) *
           (CARD:(A->bool)->num) (h:A->bool) /\
           (!(b:A).
           (b:A) IN (g:A->bool)
           ==> 
           (?(a:A) 
           (x:A).
           (a:A) IN (q:A->bool) /\
           (x:A) IN (h:A->bool) /\
           (b:A) = (v:A->A->A) (a:A) (x:A)))) [2]
  proof
    let i be A->A;
    let e be A;
    let g h be A->bool;
    let ** be A->A->A;
    (FINITE:(A->bool)->bool) (g:A->bool)
    ==> (!(x:A).
             (x:A) IN (h:A->bool)
             ==> 
             (x:A) ** (i:A->A) (x:A) = (e:A) /\
             (i:A->A) (x:A) ** (x:A) = (e:A))
    ==> (!(x:A).
             (x:A) IN (h:A->bool)
             ==> 
             (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A))
    ==> (!(x:A) 
             (y:A) 
             (z:A).
             (x:A) IN (h:A->bool) /\
             (y:A) IN (h:A->bool) /\
             (z:A) IN (h:A->bool)
             ==> 
             (x:A) ** (y:A) ** (z:A) = ((x:A) ** (y:A)) ** (z:A))
    ==> (!(x:A) 
             (y:A).
             (x:A) IN (h:A->bool) /\ (y:A) IN (h:A->bool)
             ==> 
             (x:A) ** (y:A) IN (h:A->bool))
    ==> (!(x:A).
             (x:A) IN (h:A->bool) ==> (i:A->A) (x:A) IN (h:A->bool))
    ==> (e:A) IN (h:A->bool)
    ==> (!(x:A). (x:A) IN (h:A->bool) ==> (x:A) IN (g:A->bool))
    ==> (!(x:A).
             (x:A) IN (g:A->bool)
             ==> 
             (x:A) ** (i:A->A) (x:A) = (e:A) /\
             (i:A->A) (x:A) ** (x:A) = (e:A))
    ==> (!(x:A).
             (x:A) IN (g:A->bool)
             ==> 
             (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A))
    ==> (!(x:A) 
             (y:A) 
             (z:A).
             (x:A) IN (g:A->bool) /\
             (y:A) IN (g:A->bool) /\
             (z:A) IN (g:A->bool)
             ==> 
             (x:A) ** (y:A) ** (z:A) = ((x:A) ** (y:A)) ** (z:A))
    ==> (!(x:A) 
             (y:A).
             (x:A) IN (g:A->bool) /\ (y:A) IN (g:A->bool)
             ==> 
             (x:A) ** (y:A) IN (g:A->bool))
    ==> (!(x:A).
             (x:A) IN (g:A->bool) ==> (i:A->A) (x:A) IN (g:A->bool))
    ==> (e:A) IN (g:A->bool)
    ==> (?(q:A->bool).
             (CARD:(A->bool)->num) (g:A->bool) =
             (CARD:(A->bool)->num) (q:A->bool) *
             (CARD:(A->bool)->num) (h:A->bool) /\
             (!(b:A).
             (b:A) IN (g:A->bool)
             ==> 
             (?(a:A) 
             (x:A).
             (a:A) IN (q:A->bool) /\
             (x:A) IN (h:A->bool) /\
             (b:A) = (a:A) ** (x:A)))) [3]
    proof
      assume (FINITE:(A->bool)->bool) (g:A->bool) [4];
      assume !(x:A).
                 (x:A) IN (h:A->bool)
                 ==> (x:A) ** (i:A->A) (x:A) = (e:A) /\
                     (i:A->A) (x:A) ** (x:A) = (e:A) [5];
      assume !(x:A).
                 (x:A) IN (h:A->bool)
                 ==> (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A) [6];
      assume !(x:A) (y:A) 
                 (z:A).
                 (x:A) IN (h:A->bool) /\
                 (y:A) IN (h:A->bool) /\
                 (z:A) IN (h:A->bool)
                 ==> (x:A) ** (y:A) ** (z:A) =
                     ((x:A) ** (y:A)) ** (z:A) [7];
      assume !(x:A) (y:A).
                 (x:A) IN (h:A->bool) /\ (y:A) IN (h:A->bool)
                 ==> (x:A) ** (y:A) IN (h:A->bool) [8];
      assume !(x:A).
                 (x:A) IN (h:A->bool) ==> (i:A->A) (x:A) IN (h:A->bool) [9];
      assume (e:A) IN (h:A->bool) [10];
      assume !(x:A). (x:A) IN (h:A->bool) ==> (x:A) IN (g:A->bool) [11];
      assume !(x:A).
                 (x:A) IN (g:A->bool)
                 ==> (x:A) ** (i:A->A) (x:A) = (e:A) /\
                     (i:A->A) (x:A) ** (x:A) = (e:A) [12];
      assume !(x:A).
                 (x:A) IN (g:A->bool)
                 ==> (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A) [13];
      assume !(x:A) (y:A) 
                 (z:A).
                 (x:A) IN (g:A->bool) /\
                 (y:A) IN (g:A->bool) /\
                 (z:A) IN (g:A->bool)
                 ==> (x:A) ** (y:A) ** (z:A) =
                     ((x:A) ** (y:A)) ** (z:A) [14];
      assume !(x:A) (y:A).
                 (x:A) IN (g:A->bool) /\ (y:A) IN (g:A->bool)
                 ==> (x:A) ** (y:A) IN (g:A->bool) [15];
      assume !(x:A).
                 (x:A) IN (g:A->bool) ==> (i:A->A) (x:A) IN (g:A->bool) [16];
      assume (e:A) IN (g:A->bool) [17];
      !(coset:A->A->bool).
          (\(a:A).
               {
               (b:A) | 
               (b:A) IN (g:A->bool) /\
               (?(x:A). (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))}) =
          (coset:A->A->bool)
          ==> (?(q:A->bool).
               (CARD:(A->bool)->num) (g:A->bool) =
               (CARD:(A->bool)->num) (q:A->bool) *
               (CARD:(A->bool)->num) (h:A->bool) /\
               (!(b:A).
               (b:A) IN (g:A->bool)
               ==> 
               (?(a:A) 
               (x:A).
               (a:A) IN (q:A->bool) /\
               (x:A) IN (h:A->bool) /\
               (b:A) = (a:A) ** (x:A)))) [18]
      proof
        let coset be A->A->bool;
        assume (\(a:A).
                    {(b:A) | 
                    (b:A) IN (g:A->bool) /\
                    (?(x:A).
                        (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))}) =
               (coset:A->A->bool) [19];
        !(a:A).
            (a:A) IN (g:A->bool) ==> (a:A) IN (coset:A->A->bool) (a:A) [20]
        proof
          let a be A;
          (a:A) IN (g:A->bool) ==> (a:A) IN (coset:A->A->bool) (a:A) [21]
          proof
            assume (a:A) IN (g:A->bool) [22];
            ?(x:A). (x:A) IN (h:A->bool) /\ (a:A) = (a:A) ** (x:A) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,22;
            (a:A) IN
            {(b:A) | (b:A) IN (g:A->bool) /\
                     (?(x:A).
                     (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))} [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,22,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,22,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,21;
        (!(a:A).
             (a:A) IN (g:A->bool) ==> (a:A) IN (coset:A->A->bool) (a:A))
        ==> (?(q:A->bool).
                 (CARD:(A->bool)->num) (g:A->bool) =
                 (CARD:(A->bool)->num) (q:A->bool) *
                 (CARD:(A->bool)->num) (h:A->bool) /\
                 (!(b:A).
                 (b:A) IN (g:A->bool)
                 ==> 
                 (?(a:A) 
                 (x:A).
                 (a:A) IN (q:A->bool) /\
                 (x:A) IN (h:A->bool) /\
                 (b:A) = (a:A) ** (x:A)))) [25]
        proof
          assume !(a:A).
                     (a:A) IN (g:A->bool)
                     ==> (a:A) IN (coset:A->A->bool) (a:A) [26];
          (FINITE:(A->bool)->bool) (h:A->bool) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SUBSET; SUBSET]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26;
          (FINITE:(A->bool)->bool) (h:A->bool)
          ==> (?(q:A->bool).
                   (CARD:(A->bool)->num) (g:A->bool) =
                   (CARD:(A->bool)->num) (q:A->bool) *
                   (CARD:(A->bool)->num) (h:A->bool) /\
                   (!(b:A).
                   (b:A) IN (g:A->bool)
                   ==> 
                   (?(a:A) 
                   (x:A).
                   (a:A) IN (q:A->bool) /\
                   (x:A) IN (h:A->bool) /\
                   (b:A) = (a:A) ** (x:A)))) [28]
          proof
            assume (FINITE:(A->bool)->bool) (h:A->bool) [29];
            !(a:A). (FINITE:(A->bool)->bool) ((coset:A->A->bool) (a:A)) [30]
            proof
              let a be A;
              (FINITE:(A->bool)->bool) (g:A->bool) /\
              {(b:A) | (b:A) IN (g:A->bool) /\
                       (?(x:A).
                       (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))} SUBSET
              (g:A->bool) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; SUBSET]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29;
              ?(t:A->bool).
                  (FINITE:(A->bool)->bool) (t:A->bool) /\
                  {(b:A) | 
                  (b:A) IN (g:A->bool) /\
                  (?(x:A).
                       (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))} SUBSET
                  (t:A->bool) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "g:A->bool")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,31;
              (FINITE:(A->bool)->bool)
              {(b:A) | (b:A) IN (g:A->bool) /\
                       (?(x:A).
                       (x:A) IN (h:A->bool) /\ (b:A) = (a:A) ** (x:A))} [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,33;
            (!(a:A).
                 (FINITE:(A->bool)->bool) ((coset:A->A->bool) (a:A)))
            ==> (?(q:A->bool).
                     (CARD:(A->bool)->num) (g:A->bool) =
                     (CARD:(A->bool)->num) (q:A->bool) *
                     (CARD:(A->bool)->num) (h:A->bool) /\
                     (!(b:A).
                     (b:A) IN (g:A->bool)
                     ==> 
                     (?(a:A) 
                     (x:A).
                     (a:A) IN (q:A->bool) /\
                     (x:A) IN (h:A->bool) /\
                     (b:A) = (a:A) ** (x:A)))) [34]
            proof
              assume !(a:A).
                         (FINITE:(A->bool)->bool)
                         ((coset:A->A->bool) (a:A)) [35];
              !(a:A) (x:A) 
                  (y:A).
                  (a:A) ** (x:A) = (a:A) ** (y:A)
                  ==> (y:A) IN (g:A->bool)
                  ==> (x:A) IN (g:A->bool)
                  ==> (a:A) IN (g:A->bool)
                  ==> (x:A) = (y:A) [36]
              proof
                let a x y be A;
                assume (a:A) ** (x:A) = (a:A) ** (y:A) [37];
                assume (y:A) IN (g:A->bool) [38];
                assume (x:A) IN (g:A->bool) [39];
                assume (a:A) IN (g:A->bool) [40];
                ((i:A->A) (a:A) ** (a:A)) ** (x:A) =
                ((i:A->A) (a:A) ** (a:A)) ** (y:A) [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,40,39,38,37;
                (e:A) ** (x:A) = (e:A) ** (y:A) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "((i(a):A ** a:A) ** x) = (i(a) ** a) ** y")
  (fun th -> ASM_MESON_TAC [th])),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,40,39,38,37,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(e:A ** x:A):A = e ** y")
  (fun th -> ASM_MESON_TAC [th])),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,40,39,38,37,42;
              !(a:A) (x:A) 
                  (y:A).
                  (a:A) IN (g:A->bool) /\
                  (x:A) IN (g:A->bool) /\
                  (y:A) IN (g:A->bool) /\
                  (a:A) ** (x:A) = (a:A) ** (y:A)
                  ==> (x:A) = (y:A) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,36;
              (!(a:A) (x:A) 
                   (y:A).
                   (a:A) IN (g:A->bool) /\
                   (x:A) IN (g:A->bool) /\
                   (y:A) IN (g:A->bool) /\
                   (a:A) ** (x:A) = (a:A) ** (y:A)
                   ==> (x:A) = (y:A))
              ==> (?(q:A->bool).
                       (CARD:(A->bool)->num) (g:A->bool) =
                       (CARD:(A->bool)->num) (q:A->bool) *
                       (CARD:(A->bool)->num) (h:A->bool) /\
                       (!(b:A).
                       (b:A) IN (g:A->bool)
                       ==> 
                       (?(a:A) 
                       (x:A).
                       (a:A) IN (q:A->bool) /\
                       (x:A) IN (h:A->bool) /\
                       (b:A) = (a:A) ** (x:A)))) [44]
              proof
                assume !(a:A) (x:A) 
                           (y:A).
                           (a:A) IN (g:A->bool) /\
                           (x:A) IN (g:A->bool) /\
                           (y:A) IN (g:A->bool) /\
                           (a:A) ** (x:A) = (a:A) ** (y:A)
                           ==> (x:A) = (y:A) [45];
                !(a:A).
                    (a:A) IN (g:A->bool)
                    ==> (CARD:(A->bool)->num)
                        ((coset:A->A->bool) (a:A)) =
                        (CARD:(A->bool)->num) (h:A->bool) [46]
                proof
                  let a be A;
                  assume (a:A) IN (g:A->bool) [47];
                  !(x:A).
                      ((x:A) IN (g:A->bool) /\
                       (?(x':A).
                           (x':A) IN (h:A->bool) /\
                           (x:A) = (a:A) ** (x':A))) =
                      (?(x':A).
                           (x:A) = (a:A) ** (x':A) /\
                           (x':A) IN (h:A->bool)) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47;
                  {(b:A) | (b:A) IN (g:A->bool) /\
                           (?(x:A).
                           (x:A) IN (h:A->bool) /\
                           (b:A) = (a:A) ** (x:A))} =
                  (IMAGE:(A->A)->(A->bool)->A->bool)
                  (\(x:A). (a:A) ** (x:A))
                  (h:A->bool) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47,48;
                  (coset:A->A->bool) (a:A) =
                  (IMAGE:(A->A)->(A->bool)->A->bool)
                  (\(x:A). (a:A) ** (x:A))
                  (h:A->bool) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47,49;
                  !(x:A) (y:A).
                      (x:A) IN (h:A->bool) /\
                      (y:A) IN (h:A->bool) /\
                      (a:A) ** (x:A) = (a:A) ** (y:A)
                      ==> (x:A) = (y:A) [51]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47;
                  (!(x:A) (y:A).
                       (x:A) IN (h:A->bool) /\
                       (y:A) IN (h:A->bool) /\
                       (\(x:A). (a:A) ** (x:A)) (x:A) =
                       (\(x:A). (a:A) ** (x:A)) (y:A)
                       ==> (x:A) = (y:A)) /\
                  (FINITE:(A->bool)->bool) (h:A->bool) [52]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47,51;
                  (CARD:(A->bool)->num)
                  ((IMAGE:(A->A)->(A->bool)->A->bool)
                   (\(x:A). (a:A) ** (x:A))
                  (h:A->bool)) =
                  (CARD:(A->bool)->num) (h:A->bool) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47,52;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(coset:A->A->bool) (a:A) = IMAGE (\\x. a ** x) (h:A->bool)")
  SUBST1_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,47,50,53;
                (!(a:A).
                     (a:A) IN (g:A->bool)
                     ==> (CARD:(A->bool)->num)
                         ((coset:A->A->bool) (a:A)) =
                         (CARD:(A->bool)->num) (h:A->bool))
                ==> (?(q:A->bool).
                         (CARD:(A->bool)->num) (g:A->bool) =
                         (CARD:(A->bool)->num) (q:A->bool) *
                         (CARD:(A->bool)->num) (h:A->bool) /\
                         (!(b:A).
                         (b:A) IN (g:A->bool)
                         ==> 
                         (?(a:A) 
                         (x:A).
                         (a:A) IN (q:A->bool) /\
                         (x:A) IN (h:A->bool) /\
                         (b:A) = (a:A) ** (x:A)))) [54]
                proof
                  assume !(a:A).
                             (a:A) IN (g:A->bool)
                             ==> (CARD:(A->bool)->num)
                                 ((coset:A->A->bool) (a:A)) =
                                 (CARD:(A->bool)->num) (h:A->bool) [55];
                  !(y:A) (x:A).
                      (y:A) IN (g:A->bool)
                      ==> (x:A) IN (g:A->bool)
                      ==> (i:A->A) ((x:A) ** (y:A)) =
                          (i:A->A) (y:A) ** (i:A->A) (x:A) [56]
                  proof
                    let y x be A;
                    assume (y:A) IN (g:A->bool) [57];
                    assume (x:A) IN (g:A->bool) [58];
                    (e:A) =
                    ((x:A) ** (y:A) ** (i:A->A) (y:A)) **
                    (i:A->A) (x:A) /\
                    ((x:A) ** (y:A) ** (i:A->A) (y:A)) **
                    (i:A->A) (x:A) =
                    (((x:A) ** (y:A)) ** (i:A->A) (y:A)) **
                    (i:A->A) (x:A) [59]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57;
                    ?(y':A).
                        (e:A) = (y':A) /\
                        (y':A) =
                        (((x:A) ** (y:A)) ** (i:A->A) (y:A)) **
                        (i:A->A) (x:A) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A ** (y ** i(y))) ** i(x)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57,59;
                    (e:A) =
                    (((x:A) ** (y:A)) ** (i:A->A) (y:A)) **
                    (i:A->A) (x:A) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57,60;
                    (x:A) ** (y:A) IN (g:A->bool) /\
                    (i:A->A) ((x:A) ** (y:A)) IN (g:A->bool) /\
                    (i:A->A) (y:A) ** (i:A->A) (x:A) IN (g:A->bool) /\
                    ((x:A) ** (y:A)) ** (i:A->A) ((x:A) ** (y:A)) =
                    ((x:A) ** (y:A)) **
                    (i:A->A) (y:A) **
                    (i:A->A) (x:A) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57,61;
                    ?(a:A).
                        (a:A) IN (g:A->bool) /\
                        (i:A->A) ((x:A) ** (y:A)) IN (g:A->bool) /\
                        (i:A->A) (y:A) ** (i:A->A) (x:A) IN (g:A->bool) /\
                        (a:A) ** (i:A->A) ((x:A) ** (y:A)) =
                        (a:A) ** (i:A->A) (y:A) ** (i:A->A) (x:A) [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A ** y:A) :A")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57,62;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,58,57,63;
                  !(x:A) (y:A).
                      (x:A) IN (g:A->bool) /\ (y:A) IN (g:A->bool)
                      ==> (i:A->A) ((x:A) ** (y:A)) =
                          (i:A->A) (y:A) ** (i:A->A) (x:A) [64]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,56;
                  (!(x:A) (y:A).
                       (x:A) IN (g:A->bool) /\ (y:A) IN (g:A->bool)
                       ==> (i:A->A) ((x:A) ** (y:A)) =
                           (i:A->A) (y:A) ** (i:A->A) (x:A))
                  ==> (?(q:A->bool).
                           (CARD:(A->bool)->num) (g:A->bool) =
                           (CARD:(A->bool)->num) (q:A->bool) *
                           (CARD:(A->bool)->num) (h:A->bool) /\
                           (!(b:A).
                           (b:A) IN (g:A->bool)
                           ==> 
                           (?(a:A) 
                           (x:A).
                           (a:A) IN (q:A->bool) /\
                           (x:A) IN (h:A->bool) /\
                           (b:A) = (a:A) ** (x:A)))) [65]
                  proof
                    assume !(x:A) (y:A).
                               (x:A) IN (g:A->bool) /\
                               (y:A) IN (g:A->bool)
                               ==> (i:A->A) ((x:A) ** (y:A)) =
                                   (i:A->A) (y:A) ** (i:A->A) (x:A) [66];
                    !(x:A).
                        (x:A) IN (g:A->bool)
                        ==> (i:A->A) ((i:A->A) (x:A)) = (x:A) [67]
                    proof
                      let x be A;
                      assume (x:A) IN (g:A->bool) [68];
                      (i:A->A) (x:A) IN (g:A->bool) /\
                      (i:A->A) ((i:A->A) (x:A)) IN (g:A->bool) /\
                      (x:A) IN (g:A->bool) /\
                      (i:A->A) (x:A) ** (i:A->A) ((i:A->A) (x:A)) =
                      (i:A->A) (x:A) ** (x:A) [69]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,68;
                      ?(a:A).
                          (a:A) IN (g:A->bool) /\
                          (i:A->A) ((i:A->A) (x:A)) IN (g:A->bool) /\
                          (x:A) IN (g:A->bool) /\
                          (a:A) ** (i:A->A) ((i:A->A) (x:A)) =
                          (a:A) ** (x:A) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:A->A)(x)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,68,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,68,70;
                    (!(x:A).
                         (x:A) IN (g:A->bool)
                         ==> (i:A->A) ((i:A->A) (x:A)) = (x:A))
                    ==> (?(q:A->bool).
                             (CARD:(A->bool)->num) (g:A->bool) =
                             (CARD:(A->bool)->num) (q:A->bool) *
                             (CARD:(A->bool)->num) (h:A->bool) /\
                             (!(b:A).
                             (b:A) IN (g:A->bool)
                             ==> 
                             (?(a:A) 
                             (x:A).
                             (a:A) IN (q:A->bool) /\
                             (x:A) IN (h:A->bool) /\
                             (b:A) = (a:A) ** (x:A)))) [71]
                    proof
                      assume !(x:A).
                                 (x:A) IN (g:A->bool)
                                 ==> (i:A->A) ((i:A->A) (x:A)) = (x:A) [72];
                      !(a:A) (b:A).
                          (b:A) IN (g:A->bool)
                          ==> (a:A) IN (g:A->bool)
                          ==> (coset:A->A->bool) (a:A) =
                              (coset:A->A->bool) (b:A) \/
                              (coset:A->A->bool) (a:A) INTER
                              (coset:A->A->bool) (b:A) =
                              {} [73]
                      proof
                        let a b be A;
                        assume (b:A) IN (g:A->bool) [74];
                        assume (a:A) IN (g:A->bool) [75];
                        (i:A->A) (b:A) ** (a:A) IN (h:A->bool)
                        ==> (coset:A->A->bool) (a:A) =
                            (coset:A->A->bool) (b:A) \/
                            (coset:A->A->bool) (a:A) INTER
                            (coset:A->A->bool) (b:A) =
                            {} [76]
                        proof
                          assume (i:A->A) (b:A) ** (a:A) IN (h:A->bool) [77];
                          !(x:A).
                              ((x:A) IN (g:A->bool) /\
                               (?(x':A).
                                   (x':A) IN (h:A->bool) /\
                                   (x:A) = (a:A) ** (x':A))) =
                              ((x:A) IN (g:A->bool) /\
                               (?(x':A).
                                   (x':A) IN (h:A->bool) /\
                                   (x:A) = (b:A) ** (x':A))) [78]
                          proof
                            let x be A;
                            !(x:A).
                                (x:A) IN (h:A->bool)
                                ==> (b:A) **
                                    ((i:A->A) (b:A) ** (a:A)) **
                                    (x:A) =
                                    (a:A) ** (x:A) /\
                                    (a:A) **
                                    (i:A->A) ((i:A->A) (b:A) ** (a:A)) **
                                    (x:A) =
                                    (b:A) ** (x:A) [79]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77;
                            (?(x':A).
                                 (x':A) IN (h:A->bool) /\
                                 (x:A) = (a:A) ** (x':A)) =
                            (?(x':A).
                                 (x':A) IN (h:A->bool) /\
                                 (x:A) = (b:A) ** (x':A)) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!x:A. x IN h ==> (b ** (i(b) ** a:A) ** x = a ** x) /\\\n                         (a ** i(i(b) ** a) ** x = b ** x)")
  (fun th ->
     then_ (then_ (then_ EQ_TAC (REPEAT STRIP_TAC)) (ASM_REWRITE_TAC []))
       (ASM_MESON_TAC [th]))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77,79;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77,80;
                          {(b:A) | (b:A) IN (g:A->bool) /\
                                   (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (b:A) = (a:A) ** (x:A))} =
                          {(b':A) | 
                          (b':A) IN (g:A->bool) /\
                          (?(x:A).
                               (x:A) IN (h:A->bool) /\
                               (b':A) = (b:A) ** (x:A))} [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77,78;
                          (coset:A->A->bool) (a:A) =
                          (coset:A->A->bool) (b:A) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77,81;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,77,82;
                        ~((i:A->A) (b:A) ** (a:A) IN (h:A->bool))
                        ==> (coset:A->A->bool) (a:A) =
                            (coset:A->A->bool) (b:A) \/
                            (coset:A->A->bool) (a:A) INTER
                            (coset:A->A->bool) (b:A) =
                            {} [83]
                        proof
                          assume ~((i:A->A) (b:A) ** (a:A) IN
                                   (h:A->bool)) [84];
                          !(x:A).
                              ~((x:A) IN (coset:A->A->bool) (a:A) /\
                                (x:A) IN (coset:A->A->bool) (b:A)) [85]
                          proof
                            let x be A;
                            (x:A) IN (g:A->bool)
                            ==> (?(x':A).
                                     (x':A) IN (h:A->bool) /\
                                     (x:A) = (a:A) ** (x':A)) /\
                                (?(x':A).
                                     (x':A) IN (h:A->bool) /\
                                     (x:A) = (b:A) ** (x':A))
                            ==> (F:bool) [86]
                            proof
                              assume (x:A) IN (g:A->bool) [87];
                              !(z:A) (y:A).
                                  (x:A) = (b:A) ** (z:A)
                                  ==> (z:A) IN (h:A->bool)
                                  ==> (x:A) = (a:A) ** (y:A)
                                  ==> (y:A) IN (h:A->bool)
                                  ==> (F:bool) [88]
                              proof
                                let z y be A;
                                assume (x:A) = (b:A) ** (z:A) [89];
                                assume (z:A) IN (h:A->bool) [90];
                                assume (x:A) = (a:A) ** (y:A) [91];
                                assume (y:A) IN (h:A->bool) [92];
                                (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                (i:A->A) (b:A) ** (b:A) ** (z:A) [93]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89;
                                (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                (i:A->A) (b:A) ** (b:A) ** (z:A)
                                ==> (F:bool) [94]
                                proof
                                  assume (i:A->A) (b:A) **
                                         (a:A) **
                                         (y:A) =
                                         (i:A->A) (b:A) **
                                         (b:A) **
                                         (z:A) [95];
                                  (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                  (e:A) ** (z:A) [96]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95;
                                  (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                  (e:A) ** (z:A)
                                  ==> (F:bool) [97]
                                  proof
                                    assume (i:A->A) (b:A) **
                                           (a:A) **
                                           (y:A) =
                                           (e:A) ** (z:A) [98];
                                    (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                    (z:A) [99]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98;
                                    (i:A->A) (b:A) ** (a:A) ** (y:A) =
                                    (z:A)
                                    ==> (F:bool) [100]
                                    proof
                                      assume (i:A->A) (b:A) **
                                             (a:A) **
                                             (y:A) =
                                             (z:A) [101];
                                      ((i:A->A) (b:A) ** (a:A)) **
                                      (y:A) =
                                      (z:A) [102]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101;
                                      ((i:A->A) (b:A) ** (a:A)) **
                                      (y:A) =
                                      (z:A)
                                      ==> (F:bool) [103]
                                      proof
                                        assume ((i:A->A) (b:A) **
                                                (a:A)) **
                                               (y:A) =
                                               (z:A) [104];
                                        (((i:A->A) (b:A) ** (a:A)) **
                                         (y:A)) **
                                        (i:A->A) (y:A) =
                                        (z:A) ** (i:A->A) (y:A) [105]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104;
                                        (((i:A->A) (b:A) ** (a:A)) **
                                         (y:A)) **
                                        (i:A->A) (y:A) =
                                        (z:A) ** (i:A->A) (y:A)
                                        ==> (F:bool) [106]
                                        proof
                                          assume (((i:A->A) (b:A) **
                                                   (a:A)) **
                                                  (y:A)) **
                                                 (i:A->A) (y:A) =
                                                 (z:A) **
                                                 (i:A->A) (y:A) [107];
                                          ((i:A->A) (b:A) ** (a:A)) **
                                          (y:A) **
                                          (i:A->A) (y:A) =
                                          (z:A) ** (i:A->A) (y:A) [108]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107;
                                          ((i:A->A) (b:A) ** (a:A)) **
                                          (y:A) **
                                          (i:A->A) (y:A) =
                                          (z:A) ** (i:A->A) (y:A)
                                          ==> (F:bool) [109]
                                          proof
                                            assume ((i:A->A) (b:A) **
                                                    (a:A)) **
                                                   (y:A) **
                                                   (i:A->A) (y:A) =
                                                   (z:A) **
                                                   (i:A->A) (y:A) [110];
                                            ((i:A->A) (b:A) ** (a:A)) **
                                            (e:A) =
                                            (z:A) ** (i:A->A) (y:A) [111]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110;
                                            ((i:A->A) (b:A) ** (a:A)) **
                                            (e:A) =
                                            (z:A) ** (i:A->A) (y:A)
                                            ==> (F:bool) [112]
                                            proof
                                              assume ((i:A->A) (b:A) **
                                                      (a:A)) **
                                                     (e:A) =
                                                     (z:A) **
                                                     (i:A->A) (y:A) [113];
                                              (i:A->A) (b:A) ** (a:A) =
                                              (z:A) ** (i:A->A) (y:A) [114]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,113;
                                              (i:A->A) (b:A) ** (a:A) =
                                              (z:A) ** (i:A->A) (y:A)
                                              ==> (F:bool) [115]
                                              proof
                                                assume (i:A->A) (b:A) **
                                                       (a:A) =
                                                       (z:A) **
                                                       (i:A->A) (y:A) [116];
                                                (F:bool) [117]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,113,116;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,113,116,117;
                                              (F:bool) [118]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a:A):A = z ** i(y)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,113,114,115;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,113,118;
                                            (F:bool) [119]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a:A) ** e = z ** i(y)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,111,112;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,110,119;
                                          (F:bool) [120]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a:A) ** (y ** i(y)) = z ** i(y)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,108,109;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,107,120;
                                        (F:bool) [121]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "((i(b:A) ** a:A) ** y) ** i(y) = z ** i(y)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,105,106;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,104,121;
                                      (F:bool) [122]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "((i(b:A) ** a:A) ** y):A = z") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,102,103;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,101,122;
                                    (F:bool) [123]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a:A ** y):A = z") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,99,100;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,98,123;
                                  (F:bool) [124]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a:A ** y):A = e ** z") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,96,97;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,95,124;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i(b:A) ** a ** y):A = i(b) ** b ** z") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,92,91,90,89,93,94;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "y:A") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,87,88;
                            ~((x:A) IN (g:A->bool) /\
                              (?(x':A).
                                   (x':A) IN (h:A->bool) /\
                                   (x:A) = (a:A) ** (x':A)) /\
                              (?(x':A).
                                   (x':A) IN (h:A->bool) /\
                                   (x:A) = (b:A) ** (x':A))) [125]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,86;
                            ~(((x:A) IN (g:A->bool) /\
                               (?(x':A).
                                    (x':A) IN (h:A->bool) /\
                                    (x:A) = (a:A) ** (x':A))) /\
                              (x:A) IN (g:A->bool) /\
                              (?(x':A).
                                   (x':A) IN (h:A->bool) /\
                                   (x:A) = (b:A) ** (x':A))) [126]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ (a /\\ c) <=> a /\\ b /\\ c")]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,125;
                            ~((x:A) IN
                              {(b:A) | 
                              (b:A) IN (g:A->bool) /\
                              (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (b:A) = (a:A) ** (x:A))} /\
                              (x:A) IN
                              {(b':A) | 
                              (b':A) IN (g:A->bool) /\
                              (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (b':A) = (b:A) ** (x:A))}) [127]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,126;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,127;
                          (coset:A->A->bool) (a:A) INTER
                          (coset:A->A->bool) (b:A) =
                          {} [128]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_INTER]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,85;
                          (coset:A->A->bool) (a:A) =
                          (coset:A->A->bool) (b:A) \/
                          (coset:A->A->bool) (a:A) INTER
                          (coset:A->A->bool) (b:A) =
                          {} [129]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,128;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,84,129;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "((i:A->A)(b) ** a:A) IN (h:A->bool)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,75,74,76,83;
                      !(a:A) (b:A).
                          (a:A) IN (g:A->bool) /\ (b:A) IN (g:A->bool)
                          ==> (coset:A->A->bool) (a:A) =
                              (coset:A->A->bool) (b:A) \/
                              (coset:A->A->bool) (a:A) INTER
                              (coset:A->A->bool) (b:A) =
                              {} [130]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,73;
                      (!(a:A) (b:A).
                           (a:A) IN (g:A->bool) /\ (b:A) IN (g:A->bool)
                           ==> (coset:A->A->bool) (a:A) =
                               (coset:A->A->bool) (b:A) \/
                               (coset:A->A->bool) (a:A) INTER
                               (coset:A->A->bool) (b:A) =
                               {})
                      ==> (?(q:A->bool).
                               (CARD:(A->bool)->num) (g:A->bool) =
                               (CARD:(A->bool)->num) (q:A->bool) *
                               (CARD:(A->bool)->num) (h:A->bool) /\
                               (!(b:A).
                               (b:A) IN (g:A->bool)
                               ==> 
                               (?(a:A) 
                               (x:A).
                               (a:A) IN (q:A->bool) /\
                               (x:A) IN (h:A->bool) /\
                               (b:A) = (a:A) ** (x:A)))) [131]
                      proof
                        assume !(a:A) (b:A).
                                   (a:A) IN (g:A->bool) /\
                                   (b:A) IN (g:A->bool)
                                   ==> (coset:A->A->bool) (a:A) =
                                       (coset:A->A->bool) (b:A) \/
                                       (coset:A->A->bool) (a:A) INTER
                                       (coset:A->A->bool) (b:A) =
                                       {} [132];
                        !(b:A).
                            (b:A) IN (g:A->bool)
                            ==> (?(a:A) 
                                 (x:A).
                                 (a:A) IN
                                 {
                                 (c:A) | 
                                 ?(a:A).
                                 (a:A) IN (g:A->bool) /\
                                 (c:A) =
                                 ((@):(A->bool)->A)
                                 ((coset:A->A->bool) (a:A))} /\
                                 (x:A) IN (h:A->bool) /\
                                 (b:A) = (a:A) ** (x:A)) [133]
                        proof
                          let b be A;
                          (b:A) IN (g:A->bool)
                          ==> (?(a:A) 
                                   (x:A).
                                   (a:A) IN
                                   {
                                   (c:A) | 
                                   ?(a:A).
                                   (a:A) IN (g:A->bool) /\
                                   (c:A) =
                                   ((@):(A->bool)->A)
                                   ((coset:A->A->bool) (a:A))} /\
                                   (x:A) IN (h:A->bool) /\
                                   (b:A) = (a:A) ** (x:A)) [134]
                          proof
                            assume (b:A) IN (g:A->bool) [135];
                            (b:A) IN (g:A->bool) /\
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) =
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) [136]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135;
                            ?(a:A).
                                (a:A) IN (g:A->bool) /\
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (b:A)) =
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (a:A)) [137]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:A")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,136;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            {(c:A) | ?(a:A).
                                     (a:A) IN (g:A->bool) /\
                                     (c:A) =
                                     ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (a:A))} [138]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,137;
                            ?(x:A). (coset:A->A->bool) (b:A) (x:A) [139]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135;
                            (coset:A->A->bool) (b:A)
                            (((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A))) [140]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_AX),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,139;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            (coset:A->A->bool) (b:A) [141]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,140;
                            !(C:A).
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (b:A)) =
                                (C:A)
                                ==> (C:A) IN
                                    {(b':A) | 
                                    (b':A) IN (g:A->bool) /\
                                    (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b':A) = (b:A) ** (x:A))}
                                ==> (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b:A) = (C:A) ** (x:A)) [142]
                            proof
                              let C be A;
                              assume ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (b:A)) =
                                     (C:A) [143];
                              !(c:A).
                                  (C:A) = (b:A) ** (c:A)
                                  ==> (c:A) IN (h:A->bool)
                                  ==> (C:A) IN (g:A->bool)
                                  ==> (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (b:A) = (C:A) ** (x:A)) [144]
                              proof
                                let c be A;
                                assume (C:A) = (b:A) ** (c:A) [145];
                                assume (c:A) IN (h:A->bool) [146];
                                assume (C:A) IN (g:A->bool) [147];
                                (b:A) =
                                ((b:A) ** (c:A)) ** (i:A->A) (c:A) [148]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,143,147,146,145;
                                (i:A->A) (c:A) IN (h:A->bool) /\
                                (b:A) = (C:A) ** (i:A->A) (c:A) [149]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,143,147,146,145,148;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:A->A)(c)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,143,147,146,145,149;
                              (C:A) IN (g:A->bool) /\
                              (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (C:A) = (b:A) ** (x:A))
                              ==> (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (b:A) = (C:A) ** (x:A)) [150]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "c:A") STRIP_ASSUME_TAC))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,143,144;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,143,150;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            {(b':A) | 
                            (b':A) IN (g:A->bool) /\
                            (?(x:A).
                                 (x:A) IN (h:A->bool) /\
                                 (b':A) = (b:A) ** (x:A))}
                            ==> (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b:A) =
                                     ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (b:A)) **
                                     (x:A)) [151]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "C = (@)((coset:A->A->bool) b)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,142;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            (\(a:A).
                                 {(b:A) | 
                                 (b:A) IN (g:A->bool) /\
                                 (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b:A) = (a:A) ** (x:A))})
                            (b:A)
                            ==> (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b:A) =
                                     ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (b:A)) **
                                     (x:A)) [152]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,151;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            (coset:A->A->bool) (b:A)
                            ==> (?(x:A).
                                     (x:A) IN (h:A->bool) /\
                                     (b:A) =
                                     ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (b:A)) **
                                     (x:A)) [153]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RATOR_CONV) [SYM th])),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,152;
                            ?(x:A).
                                (x:A) IN (h:A->bool) /\
                                (b:A) =
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (b:A)) **
                                (x:A) [154]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(@)((coset:A->A->bool) b) IN (coset b)") MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,141,153;
                            ((@):(A->bool)->A)
                            ((coset:A->A->bool) (b:A)) IN
                            {(c:A) | ?(a:A).
                                     (a:A) IN (g:A->bool) /\
                                     (c:A) =
                                     ((@):(A->bool)->A)
                                     ((coset:A->A->bool) (a:A))} /\
                            (?(x:A).
                                 (x:A) IN (h:A->bool) /\
                                 (b:A) =
                                 ((@):(A->bool)->A)
                                 ((coset:A->A->bool) (b:A)) **
                                 (x:A)) [155]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,138,154;
                            ?(x:A).
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (b:A)) IN
                                {(c:A) | 
                                ?(a:A).
                                    (a:A) IN (g:A->bool) /\
                                    (c:A) =
                                    ((@):(A->bool)->A)
                                    ((coset:A->A->bool) (a:A))} /\
                                (x:A) IN (h:A->bool) /\
                                (b:A) =
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (b:A)) **
                                (x:A) [156]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,155;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(@)((coset:A->A->bool) b)")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,135,156;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,134;
                        !(q:A->bool).
                            {(c:A) | 
                            ?(a:A).
                                (a:A) IN (g:A->bool) /\
                                (c:A) =
                                ((@):(A->bool)->A)
                                ((coset:A->A->bool) (a:A))} =
                            (q:A->bool)
                            ==> (!(b:A).
                                 (b:A) IN (g:A->bool)
                                 ==> 
                                 (?(a:A) 
                                 (x:A).
                                 (a:A) IN (q:A->bool) /\
                                 (x:A) IN (h:A->bool) /\
                                 (b:A) = (a:A) ** (x:A)))
                            ==> (CARD:(A->bool)->num) (g:A->bool) =
                                (CARD:(A->bool)->num) (q:A->bool) *
                                (CARD:(A->bool)->num) (h:A->bool) [157]
                        proof
                          let q be A->bool;
                          assume {(c:A) | ?(a:A).
                                          (a:A) IN (g:A->bool) /\
                                          (c:A) =
                                          ((@):(A->bool)->A)
                                          ((coset:A->A->bool) (a:A))} =
                                 (q:A->bool) [158];
                          (!(b:A).
                               (b:A) IN (g:A->bool)
                               ==> (?(a:A) 
                                   (x:A).
                                   (a:A) IN (q:A->bool) /\
                                   (x:A) IN (h:A->bool) /\
                                   (b:A) = (a:A) ** (x:A)))
                          ==> (CARD:(A->bool)->num) (g:A->bool) =
                              (CARD:(A->bool)->num) (q:A->bool) *
                              (CARD:(A->bool)->num) (h:A->bool) [159]
                          proof
                            assume !(b:A).
                                       (b:A) IN (g:A->bool)
                                       ==> (?(a:A) 
                                            (x:A).
                                            (a:A) IN (q:A->bool) /\
                                            (x:A) IN (h:A->bool) /\
                                            (b:A) = (a:A) ** (x:A)) [160];
                            !(b:A) (a:A).
                                (a:A) IN (g:A->bool) /\
                                (b:A) IN (g:A->bool) /\
                                (a:A) IN (coset:A->A->bool) (b:A)
                                ==> (b:A) IN (coset:A->A->bool) (a:A) [161]
                            proof
                              let b a be A;
                              (a:A) IN (g:A->bool)
                              ==> (b:A) IN (g:A->bool)
                              ==> (a:A) IN (g:A->bool)
                              ==> (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (a:A) = (b:A) ** (x:A))
                              ==> (b:A) IN (g:A->bool) /\
                                  (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (b:A) = (a:A) ** (x:A)) [162]
                              proof
                                assume (a:A) IN (g:A->bool) [163];
                                assume (b:A) IN (g:A->bool) [164];
                                assume (a:A) IN (g:A->bool) [165];
                                !(c:A).
                                    (a:A) = (b:A) ** (c:A)
                                    ==> (c:A) IN (h:A->bool)
                                    ==> (b:A) IN (g:A->bool) /\
                                        (?(x:A).
                                         (x:A) IN (h:A->bool) /\
                                         (b:A) = (a:A) ** (x:A)) [166]
                                proof
                                  let c be A;
                                  assume (a:A) = (b:A) ** (c:A) [167];
                                  assume (c:A) IN (h:A->bool) [168];
                                  (i:A->A) (c:A) IN (h:A->bool) /\
                                  (b:A) =
                                  ((b:A) ** (c:A)) ** (i:A->A) (c:A) [169]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,165,164,165,168,167;
                                  ?(x:A).
                                      (x:A) IN (h:A->bool) /\
                                      (b:A) = ((b:A) ** (c:A)) ** (x:A) [170]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:A->A) c")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,165,164,165,168,167,169;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,165,164,165,168,167,170;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A") STRIP_ASSUME_TAC)),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,165,164,165,166;
                              (a:A) IN (g:A->bool) /\
                              (b:A) IN (g:A->bool) /\
                              (a:A) IN (g:A->bool) /\
                              (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (a:A) = (b:A) ** (x:A))
                              ==> (b:A) IN (g:A->bool) /\
                                  (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (b:A) = (a:A) ** (x:A)) [171]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,162;
                              (a:A) IN (g:A->bool) /\
                              (b:A) IN (g:A->bool) /\
                              (a:A) IN
                              {(b':A) | 
                              (b':A) IN (g:A->bool) /\
                              (?(x:A).
                                   (x:A) IN (h:A->bool) /\
                                   (b':A) = (b:A) ** (x:A))}
                              ==> (b:A) IN
                                  {(b:A) | 
                                  (b:A) IN (g:A->bool) /\
                                  (?(x:A).
                                       (x:A) IN (h:A->bool) /\
                                       (b:A) = (a:A) ** (x:A))} [172]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,171;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,172;
                            !(a:A) (b:A).
                                (a:A) IN (g:A->bool) /\
                                (b:A) IN (g:A->bool) /\
                                (a:A) IN (coset:A->A->bool) (b:A)
                                ==> (b:A) IN (coset:A->A->bool) (a:A) [173]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,161;
                            (!(a:A) (b:A).
                                 (a:A) IN (g:A->bool) /\
                                 (b:A) IN (g:A->bool) /\
                                 (a:A) IN (coset:A->A->bool) (b:A)
                                 ==> (b:A) IN (coset:A->A->bool) (a:A))
                            ==> (CARD:(A->bool)->num) (g:A->bool) =
                                (CARD:(A->bool)->num) (q:A->bool) *
                                (CARD:(A->bool)->num) (h:A->bool) [174]
                            proof
                              assume !(a:A) (b:A).
                                         (a:A) IN (g:A->bool) /\
                                         (b:A) IN (g:A->bool) /\
                                         (a:A) IN
                                         (coset:A->A->bool) (b:A)
                                         ==> (b:A) IN
                                             (coset:A->A->bool) (a:A) [175];
                              !(b:A) (a:A) 
                                  (c:A).
                                  (a:A) IN (coset:A->A->bool) (b:A) /\
                                  (b:A) IN (coset:A->A->bool) (c:A) /\
                                  (c:A) IN (g:A->bool)
                                  ==> (a:A) IN (coset:A->A->bool) (c:A) [176]
                              proof
                                let b a c be A;
                                !(x':A) (x:A).
                                    (c:A) IN (g:A->bool)
                                    ==> (b:A) = (c:A) ** (x':A)
                                    ==> (x':A) IN (h:A->bool)
                                    ==> (b:A) IN (g:A->bool)
                                    ==> (a:A) = (b:A) ** (x:A)
                                    ==> (x:A) IN (h:A->bool)
                                    ==> (a:A) IN (g:A->bool)
                                    ==> (a:A) IN (g:A->bool) /\
                                        (?(x:A).
                                         (x:A) IN (h:A->bool) /\
                                         (a:A) = (c:A) ** (x:A)) [177]
                                proof
                                  let x' x be A;
                                  assume (c:A) IN (g:A->bool) [178];
                                  assume (b:A) = (c:A) ** (x':A) [179];
                                  assume (x':A) IN (h:A->bool) [180];
                                  assume (b:A) IN (g:A->bool) [181];
                                  assume (a:A) = (b:A) ** (x:A) [182];
                                  assume (x:A) IN (h:A->bool) [183];
                                  assume (a:A) IN (g:A->bool) [184];
                                  ?(x'':A).
                                      (x'':A) IN (h:A->bool) /\
                                      ((c:A) ** (x':A)) ** (x:A) =
                                      (c:A) ** (x'':A) [185]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,184,183,182,181,180,179,178;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,184,183,182,181,180,179,178,185;
                                ((a:A) IN (g:A->bool) /\
                                 (?(x:A).
                                      (x:A) IN (h:A->bool) /\
                                      (a:A) = (b:A) ** (x:A))) /\
                                ((b:A) IN (g:A->bool) /\
                                 (?(x:A).
                                      (x:A) IN (h:A->bool) /\
                                      (b:A) = (c:A) ** (x:A))) /\
                                (c:A) IN (g:A->bool)
                                ==> (a:A) IN (g:A->bool) /\
                                    (?(x:A).
                                         (x:A) IN (h:A->bool) /\
                                         (a:A) = (c:A) ** (x:A)) [186]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,177;
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (a :A))
                                     ((GSPEC :(A->bool)->A->bool)
                                      (\(v :A).
                                       (((?) :(A->bool)->bool)
                                        (\(b' :A).
                                         ((((SETSPEC :A->bool->A->bool)
                                            (v :A))
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :A->(A->bool)->bool)
                                               (b' :A)) (g :A->bool)))
                                            (((?) :(A->bool)->bool)
                                             (\(x :A).
                                              ((((/\) :bool->bool->bool)
                                                ((((IN) :A->(A->bool)->bool)
                                                  (x :A)) (h :A->bool)))
                                               ((((=) :A->A->bool)
                                                 (b' :A))
                                                ((((**) :A->A->A)
                                                  (b :A)) (x :A))))))))
                                          (b' :A))))))))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (b :A))
                                      ((GSPEC :(A->bool)->A->bool)
                                       (\(v :A).
                                        (((?) :(A->bool)->bool)
                                         (\(b :A).
                                          ((((SETSPEC :A->bool->A->bool)
                                             (v :A))
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :A->(A->bool)->bool)
                                                (b :A)) (g :A->bool)))
                                             (((?) :(A->bool)->bool)
                                              (\(x :A).
                                               ((((/\) :bool->bool->bool)
                                                 ((((IN) :A->(A->bool)->bool)
                                                   (x :A))
                                                  (h :A->bool)))
                                                ((((=) :A->A->bool)
                                                  (b :A))
                                                 ((((**) :A->A->A)
                                                   (c :A)) (x :A))))))))
                                           (b :A))))))))
                                    ((((IN) :A->(A->bool)->bool)
                                      (c :A)) (g :A->bool)))))
                                 ((((IN) :A->(A->bool)->bool) (a :A))
                                  ((GSPEC :(A->bool)->A->bool)
                                   (\(v :A).
                                    (((?) :(A->bool)->bool)
                                     (\(b :A).
                                      ((((SETSPEC :A->bool->A->bool)
                                         (v :A))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :A->(A->bool)->bool)
                                            (b :A)) (g :A->bool)))
                                         (((?) :(A->bool)->bool)
                                          (\(x :A).
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :A->(A->bool)->bool)
                                               (x :A)) (h :A->bool)))
                                            ((((=) :A->A->bool) (b :A))
                                             ((((**) :A->A->A) (c :A))
                                              (x :A)))))))) (b :A)))))))) [187]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,186;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,187;
                              !(a:A) (b:A) 
                                  (c:A).
                                  (a:A) IN (coset:A->A->bool) (b:A) /\
                                  (b:A) IN (coset:A->A->bool) (c:A) /\
                                  (c:A) IN (g:A->bool)
                                  ==> (a:A) IN (coset:A->A->bool) (c:A) [188]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,176;
                              (!(a:A) (b:A) 
                                   (c:A).
                                   (a:A) IN (coset:A->A->bool) (b:A) /\
                                   (b:A) IN (coset:A->A->bool) (c:A) /\
                                   (c:A) IN (g:A->bool)
                                   ==> (a:A) IN
                                       (coset:A->A->bool) (c:A))
                              ==> (CARD:(A->bool)->num) (g:A->bool) =
                                  (CARD:(A->bool)->num) (q:A->bool) *
                                  (CARD:(A->bool)->num) (h:A->bool) [189]
                              proof
                                assume !(a:A) (b:A) 
                                           (c:A).
                                           (a:A) IN
                                           (coset:A->A->bool) (b:A) /\
                                           (b:A) IN
                                           (coset:A->A->bool) (c:A) /\
                                           (c:A) IN (g:A->bool)
                                           ==> (a:A) IN
                                               (coset:A->A->bool) (c:A) [190];
                                !(a:A) (b:A).
                                    (a:A) IN (g:A->bool) /\
                                    (?(x:A).
                                         (x:A) IN (h:A->bool) /\
                                         (a:A) = (b:A) ** (x:A))
                                    ==> (a:A) IN (g:A->bool) [191]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190;
                                !(a:A) (b:A).
                                    (a:A) IN
                                    {(b':A) | 
                                    (b':A) IN (g:A->bool) /\
                                    (?(x:A).
                                         (x:A) IN (h:A->bool) /\
                                         (b':A) = (b:A) ** (x:A))}
                                    ==> (a:A) IN (g:A->bool) [192]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,191;
                                !(a:A) (b:A).
                                    (a:A) IN (coset:A->A->bool) (b:A)
                                    ==> (a:A) IN (g:A->bool) [193]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,192;
                                (!(a:A) (b:A).
                                     (a:A) IN (coset:A->A->bool) (b:A)
                                     ==> (a:A) IN (g:A->bool))
                                ==> (CARD:(A->bool)->num) (g:A->bool) =
                                    (CARD:(A->bool)->num) (q:A->bool) *
                                    (CARD:(A->bool)->num) (h:A->bool) [194]
                                proof
                                  assume !(a:A) (b:A).
                                             (a:A) IN
                                             (coset:A->A->bool) (b:A)
                                             ==> (a:A) IN (g:A->bool) [195];
                                  (!(a:A) (b:A).
                                       (a:A) IN (g:A->bool) /\
                                       (b:A) IN (g:A->bool) /\
                                       (a:A) IN
                                       (coset:A->A->bool) (b:A)
                                       ==> (b:A) IN
                                           (coset:A->A->bool) (a:A))
                                  ==> (!(a:A) 
                                           (b:A) 
                                           (c:A).
                                           (a:A) IN
                                           (coset:A->A->bool) (b:A) /\
                                           (b:A) IN
                                           (coset:A->A->bool) (c:A) /\
                                           (c:A) IN (g:A->bool)
                                           ==> 
                                           (a:A) IN
                                           (coset:A->A->bool) (c:A))
                                  ==> (!(a:A) 
                                           (b:A).
                                           (a:A) IN
                                           (coset:A->A->bool) (b:A)
                                           ==> 
                                           (a:A) IN (g:A->bool))
                                  ==> (!(a:A) 
                                           (b:A).
                                           (a:A) IN
                                           (coset:A->A->bool) (b:A) /\
                                           (b:A) IN (g:A->bool)
                                           ==> 
                                           (!(x:A).
                                           ((x:A) IN
                                           (coset:A->A->bool) (a:A)) =
                                           ((x:A) IN
                                           (coset:A->A->bool) (b:A)))) [196]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160;
                                  !(a:A) (b:A).
                                      (a:A) IN (coset:A->A->bool) (b:A) /\
                                      (b:A) IN (g:A->bool)
                                      ==> (!(x:A).
                                           ((x:A) IN
                                           (coset:A->A->bool) (a:A)) =
                                           ((x:A) IN
                                           (coset:A->A->bool) (b:A))) [197]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "!a:A b:A. a IN coset(b) ==> a IN g";
  parse_term
    "!a:A b c. a IN coset(b) /\\ b IN coset(c) /\\ c IN g ==> a IN coset(c)";
  parse_term "!a:A b. a IN g /\\ b IN g /\\ a IN coset(b) ==> b IN coset(a)"]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,196;
                                  !(a:A) (b:A).
                                      (a:A) IN (coset:A->A->bool) (b:A) /\
                                      (b:A) IN (g:A->bool)
                                      ==> (coset:A->A->bool) (a:A) =
                                          (coset:A->A->bool) (b:A) [198]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,197;
                                  (!(a:A) (b:A).
                                       (a:A) IN
                                       (coset:A->A->bool) (b:A) /\
                                       (b:A) IN (g:A->bool)
                                       ==> (coset:A->A->bool) (a:A) =
                                           (coset:A->A->bool) (b:A))
                                  ==> (CARD:(A->bool)->num) (g:A->bool) =
                                      (CARD:(A->bool)->num) (q:A->bool) *
                                      (CARD:(A->bool)->num) (h:A->bool) [199]
                                  proof
                                    assume !(a:A) (b:A).
                                               (a:A) IN
                                               (coset:A->A->bool) (b:A) /\
                                               (b:A) IN (g:A->bool)
                                               ==> (coset:A->A->bool)
                                                   (a:A) =
                                                   (coset:A->A->bool)
                                                   (b:A) [200];
                                    !(a:A).
                                        (a:A) IN (g:A->bool)
                                        ==> ((@):(A->bool)->A)
                                            ((coset:A->A->bool) (a:A)) IN
                                            (coset:A->A->bool) (a:A) [201]
                                    proof
                                      let a be A;
                                      assume (a:A) IN (g:A->bool) [202];
                                      (a:A) IN (coset:A->A->bool) (a:A)
                                      ==> ((@):(A->bool)->A)
                                          ((coset:A->A->bool) (a:A)) IN
                                          (coset:A->A->bool) (a:A) [203]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN; SELECT_AX]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,29,35,45,55,66,72,132,158,160,175,190,195,200,202;
                                      ((a:A) IN (g:A->bool)
                                       ==> (a:A) IN
                                           (coset:A->A->bool) (a:A))
                                      ==> ((@):(A->bool)->A)
                                          ((coset:A->A->bool) (a:A)) IN
                                          (coset:A->A->bool) (a:A) [204]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,29,35,45,55,66,72,132,158,160,175,190,195,200,202,203;
                                      (!(a:A).
                                           (a:A) IN (g:A->bool)
                                           ==> (a:A) IN
                                               (coset:A->A->bool) (a:A))
                                      ==> ((@):(A->bool)->A)
                                          ((coset:A->A->bool) (a:A)) IN
                                          (coset:A->A->bool) (a:A) [205]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,29,35,45,55,66,72,132,158,160,175,190,195,200,202,204;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!a:A. a IN g ==> a IN coset a")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,202,205;
                                    (!(a:A).
                                         (a:A) IN (g:A->bool)
                                         ==> ((@):(A->bool)->A)
                                             ((coset:A->A->bool) (a:A)) IN
                                             (coset:A->A->bool) (a:A))
                                    ==> (CARD:(A->bool)->num)
                                        (g:A->bool) =
                                        (CARD:(A->bool)->num)
                                        (q:A->bool) *
                                        (CARD:(A->bool)->num)
                                        (h:A->bool) [206]
                                    proof
                                      assume !(a:A).
                                                 (a:A) IN (g:A->bool)
                                                 ==> ((@):(A->bool)->A)
                                                     ((coset:A->A->bool)
                                                     (a:A)) IN
                                                     (coset:A->A->bool)
                                                     (a:A) [207];
                                      !(a:A).
                                          (a:A) IN (q:A->bool)
                                          ==> (a:A) IN (g:A->bool) [208]
                                      proof
                                        let a be A;
                                        !(a':A).
                                            (a:A) =
                                            ((@):(A->bool)->A)
                                            ((coset:A->A->bool) (a':A))
                                            ==> (a':A) IN (g:A->bool)
                                            ==> (a:A) IN (g:A->bool) [209]
                                        proof
                                          let a' be A;
                                          assume (a:A) =
                                                 ((@):(A->bool)->A)
                                                 ((coset:A->A->bool)
                                                 (a':A)) [210];
                                          assume (a':A) IN (g:A->bool) [211];
                                          ((@):(A->bool)->A)
                                          ((coset:A->A->bool) (a':A)) IN
                                          (g:A->bool) [212]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,211,210;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,211,210,212;
                                        (?(a':A).
                                             (a':A) IN (g:A->bool) /\
                                             (a:A) =
                                             ((@):(A->bool)->A)
                                             ((coset:A->A->bool)
                                             (a':A)))
                                        ==> (a:A) IN (g:A->bool) [213]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,209;
                                        (a:A) IN
                                        {(c:A) | ?(a:A).
                                                 (a:A) IN (g:A->bool) /\
                                                 (c:A) =
                                                 ((@):(A->bool)->A)
                                                 (
                                                 (coset:A->A->bool)
                                                 (a:A))}
                                        ==> (a:A) IN (g:A->bool) [214]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,213;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "q"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,214;
                                      (!(a:A).
                                           (a:A) IN (q:A->bool)
                                           ==> (a:A) IN (g:A->bool))
                                      ==> (CARD:(A->bool)->num)
                                          (g:A->bool) =
                                          (CARD:(A->bool)->num)
                                          (q:A->bool) *
                                          (CARD:(A->bool)->num)
                                          (h:A->bool) [215]
                                      proof
                                        assume !(a:A).
                                                   (a:A) IN (q:A->bool)
                                                   ==> (a:A) IN
                                                       (g:A->bool) [216];
                                        !(a':A) (a:A) 
                                            (x':A) 
                                            (x:A).
                                            (a:A) IN (q:A->bool) /\
                                            (a':A) IN (q:A->bool) /\
                                            (x:A) IN (h:A->bool) /\
                                            (x':A) IN (h:A->bool) /\
                                            (a':A) ** (x':A) =
                                            (a:A) ** (x:A)
                                            ==> (a':A) = (a:A) /\
                                                (x':A) = (x:A) [217]
                                        proof
                                          let a' a x' x be A;
                                          (a':A) ** (x':A) =
                                          (a:A) ** (x:A)
                                          ==> (x':A) IN (h:A->bool)
                                          ==> (x:A) IN (h:A->bool)
                                          ==> (?(a':A).
                                                   (a':A) IN
                                                   (g:A->bool) /\
                                                   (a:A) =
                                                   ((@):(A->bool)->A)
                                                   (
                                                   (coset:A->A->bool)
                                                   (a':A))) /\
                                              (?(a:A).
                                                   (a:A) IN (g:A->bool) /\
                                                   (a':A) =
                                                   ((@):(A->bool)->A)
                                                   (
                                                   (coset:A->A->bool)
                                                   (a:A)))
                                          ==> (a':A) = (a:A) /\
                                              (x':A) = (x:A) [218]
                                          proof
                                            assume (a':A) ** (x':A) =
                                                   (a:A) ** (x:A) [219];
                                            assume (x':A) IN
                                                   (h:A->bool) [220];
                                            assume (x:A) IN (h:A->bool) [221];
                                            !(a2:A) (a1:A).
                                                (a':A) =
                                                ((@):(A->bool)->A)
                                                ((coset:A->A->bool)
                                                (a2:A))
                                                ==> (a2:A) IN
                                                    (g:A->bool)
                                                ==> (a:A) =
                                                    ((@):(A->bool)->A)
                                                    ((coset:A->A->bool)
                                                    (a1:A))
                                                ==> (a1:A) IN
                                                    (g:A->bool)
                                                ==> (a':A) = (a:A) /\
                                                    (x':A) = (x:A) [222]
                                            proof
                                              let a2 a1 be A;
                                              assume (a':A) =
                                                     ((@):(A->bool)->A)
                                                     ((coset:A->A->bool)
                                                     (a2:A)) [223];
                                              assume (a2:A) IN
                                                     (g:A->bool) [224];
                                              assume (a:A) =
                                                     ((@):(A->bool)->A)
                                                     ((coset:A->A->bool)
                                                     (a1:A)) [225];
                                              assume (a1:A) IN
                                                     (g:A->bool) [226];
                                              ((@):(A->bool)->A)
                                              ((coset:A->A->bool)
                                              (a1:A)) IN
                                              (g:A->bool) /\
                                              ((@):(A->bool)->A)
                                              ((coset:A->A->bool)
                                              (a2:A)) IN
                                              (g:A->bool) [227]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223;
                                              (a:A) IN (g:A->bool) /\
                                              (a':A) IN (g:A->bool) [228]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,227;
                                              (a':A) IN (g:A->bool)
                                              ==> (a:A) IN (g:A->bool)
                                              ==> (a':A) = (a:A) /\
                                                  (x':A) = (x:A) [229]
                                              proof
                                                assume (a':A) IN
                                                       (g:A->bool) [230];
                                                assume (a:A) IN
                                                       (g:A->bool) [231];
                                                (a':A) = (a:A)
                                                ==> (x':A) = (x:A) [232]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230;
                                                (a:A) IN
                                                (coset:A->A->bool)
                                                (a1:A) /\
                                                (a1:A) IN (g:A->bool) [233]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230;
                                                (coset:A->A->bool)
                                                (a:A) =
                                                (coset:A->A->bool)
                                                (a1:A) [234]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,233;
                                                (coset:A->A->bool)
                                                (a1:A) =
                                                (coset:A->A->bool)
                                                (a:A) [235]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,234;
                                                (a':A) IN
                                                (coset:A->A->bool)
                                                (a2:A) /\
                                                (a2:A) IN (g:A->bool) [236]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230;
                                                (coset:A->A->bool)
                                                (a':A) =
                                                (coset:A->A->bool)
                                                (a2:A) [237]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,236;
                                                (coset:A->A->bool)
                                                (a2:A) =
                                                (coset:A->A->bool)
                                                (a':A) [238]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,237;
                                                (coset:A->A->bool)
                                                (a1:A) =
                                                (coset:A->A->bool)
                                                (a:A) /\
                                                (coset:A->A->bool)
                                                (a2:A) =
                                                (coset:A->A->bool)
                                                (a':A) [239]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,235,238;
                                                (a':A) IN (g:A->bool)
                                                ==> (a:A) IN
                                                    (g:A->bool)
                                                ==> (a':A) =
                                                    ((@):(A->bool)->A)
                                                    ((coset:A->A->bool)
                                                    (a':A))
                                                ==> (a2:A) IN
                                                    (g:A->bool)
                                                ==> (a:A) =
                                                    ((@):(A->bool)->A)
                                                    ((coset:A->A->bool)
                                                    (a:A))
                                                ==> (a':A) = (a:A) [240]
                                                proof
                                                  assume (a':A) IN
                                                         (g:A->bool) [241];
                                                  assume (a:A) IN
                                                         (g:A->bool) [242];
                                                  assume (a':A) =
                                                         ((@):(A->bool)->A)
                                                         ((coset:A->A->bool)
                                                         (a':A)) [243];
                                                  assume (a2:A) IN
                                                         (g:A->bool) [244];
                                                  assume (a:A) =
                                                         ((@):(A->bool)->A)
                                                         ((coset:A->A->bool)
                                                         (a:A)) [245];
                                                  (a':A) =
                                                  ((a':A) ** (x':A)) **
                                                  (i:A->A) (x':A) [246]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,226,245,244,243,242,241;
                                                  ((a':A) ** (x':A)) **
                                                  (i:A->A) (x':A) =
                                                  ((a:A) ** (x:A)) **
                                                  (i:A->A) (x':A)
                                                  ==> (a':A) =
                                                      ((a:A) ** (x:A)) **
                                                      (i:A->A) (x':A) [247]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,226,245,244,243,242,241,246;
                                                  (a':A) ** (x':A) =
                                                  (a:A) ** (x:A)
                                                  ==> (a':A) =
                                                      ((a:A) ** (x:A)) **
                                                      (i:A->A) (x':A) [248]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "(i:A->A) x'")))
     (AP_TERM (parse_term "(**):A->A->A")))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,226,245,244,243,242,241,247;
                                                  (a':A) =
                                                  ((a:A) ** (x:A)) **
                                                  (i:A->A) (x':A) [249]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a':A ** x':A):A = a ** x")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,248;
                                                  (x:A) **
                                                  (i:A->A) (x':A) IN
                                                  (h:A->bool) /\
                                                  (a':A) =
                                                  (a:A) **
                                                  (x:A) **
                                                  (i:A->A) (x':A) [250]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,249;
                                                  ?(x:A).
                                                      (x:A) IN
                                                      (h:A->bool) /\
                                                      (a':A) =
                                                      (a:A) ** (x:A) [251]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A ** (i:A->A)(x')):A")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,250;
                                                  (a':A) IN (g:A->bool) /\
                                                  (?(x:A).
                                                       (x:A) IN
                                                       (h:A->bool) /\
                                                       (a':A) =
                                                       (a:A) ** (x:A)) [252]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,251;
                                                  (a':A) IN
                                                  {(b:A) | (b:A) IN
                                                           (g:A->bool) /\
                                                           (?(x:A).
                                                           (x:A) IN
                                                           (h:A->bool) /\
                                                           (b:A) =
                                                           (a:A) **
                                                           (x:A))} [253]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,252;
                                                  (a':A) IN
                                                  (coset:A->A->bool)
                                                  (a:A) [254]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "coset"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,253;
                                                  (a':A) IN
                                                  (coset:A->A->bool)
                                                  (a:A) /\
                                                  (a:A) IN (g:A->bool) [255]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,254;
                                                  (coset:A->A->bool)
                                                  (a':A) =
                                                  (coset:A->A->bool)
                                                  (a:A) [256]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,255;
                                                  ((@):(A->bool)->A)
                                                  ((coset:A->A->bool)
                                                  (a':A)) =
                                                  ((@):(A->bool)->A)
                                                  ((coset:A->A->bool)
                                                  (a:A)) [257]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,256;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,245,244,243,242,241,257;
                                                (coset:A->A->bool)
                                                (a1:A) =
                                                (coset:A->A->bool)
                                                (a:A) /\
                                                (coset:A->A->bool)
                                                (a2:A) =
                                                (coset:A->A->bool)
                                                (a':A)
                                                ==> (a':A) = (a:A) [258]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,240;
                                                (a':A) = (a:A) [259]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "((coset:A->A->bool) a1 = coset a) /\\ (coset a2 = coset a')")
  MP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,239,258;
                                                ((a':A) = (a:A)
                                                 ==> (x':A) = (x:A)) /\
                                                (a':A) = (a:A) [260]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,232,259;
                                                (a':A) = (a:A) /\
                                                (x':A) = (x:A) [261]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> b) /\\ a ==> a /\\ b"))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,260;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,231,230,261;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a:A IN g /\\ a' IN g") STRIP_ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,226,225,224,223,228,229;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "a1:A") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "a2:A") STRIP_ASSUME_TAC))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,221,220,219,222;
                                          (x:A) IN (h:A->bool) /\
                                          (x':A) IN (h:A->bool) /\
                                          (a':A) ** (x':A) =
                                          (a:A) ** (x:A)
                                          ==> (?(a':A).
                                                   (a':A) IN
                                                   (g:A->bool) /\
                                                   (a:A) =
                                                   ((@):(A->bool)->A)
                                                   (
                                                   (coset:A->A->bool)
                                                   (a':A))) /\
                                              (?(a:A).
                                                   (a:A) IN (g:A->bool) /\
                                                   (a':A) =
                                                   ((@):(A->bool)->A)
                                                   (
                                                   (coset:A->A->bool)
                                                   (a:A)))
                                          ==> (a':A) = (a:A) /\
                                              (x':A) = (x:A) [262]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,218;
                                          (?(a':A).
                                               (a':A) IN (g:A->bool) /\
                                               (a:A) =
                                               ((@):(A->bool)->A)
                                               ((coset:A->A->bool)
                                               (a':A))) /\
                                          (?(a:A).
                                               (a:A) IN (g:A->bool) /\
                                               (a':A) =
                                               ((@):(A->bool)->A)
                                               ((coset:A->A->bool)
                                               (a:A))) /\
                                          (x:A) IN (h:A->bool) /\
                                          (x':A) IN (h:A->bool) /\
                                          (a':A) ** (x':A) =
                                          (a:A) ** (x:A)
                                          ==> (a':A) = (a:A) /\
                                              (x':A) = (x:A) [263]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(c ==> a /\\ b ==> d) ==> a /\\ b /\\ c ==> d"))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,262;
                                          ((((==>) :bool->bool->bool)
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :A->(A->bool)->bool)
                                                (a :A))
                                               ((GSPEC :(A->bool)->A->bool)
                                                (\(v :A).
                                                 (((?) :(A->bool)->bool)
                                                  (\(c :A).
                                                   ((((SETSPEC :A->bool->A->bool)
                                                      (v :A))
                                                     (((?) :(A->bool)->bool)
                                                      (\(a :A).
                                                       ((((/\) :bool->bool->bool)
                                                         ((((IN) :A->(A->bool)->bool)
                                                           (a :A))
                                                          (g :A->bool)))
                                                        ((((=) :A->A->bool)
                                                          (c :A))
                                                         (((@) :(A->bool)->A)
                                                          ((coset :A->A->bool)
                                                           (a :A))))))))
                                                    (c :A))))))))
                                             ((((/\) :bool->bool->bool)
                                               ((((IN) :A->(A->bool)->bool)
                                                 (a' :A))
                                                ((GSPEC :(A->bool)->A->bool)
                                                 (\(v :A).
                                                  (((?) :(A->bool)->bool)
                                                   (\(c :A).
                                                    ((((SETSPEC :A->bool->A->bool)
                                                       (v :A))
                                                      (((?) :(A->bool)->bool)
                                                       (\(a :A).
                                                        ((((/\) :bool->bool->bool)
                                                          ((((IN) :A->(A->bool)->bool)
                                                            (a :A))
                                                           (g :A->bool)))
                                                         ((((=) :A->A->bool)
                                                           (c :A))
                                                          (((@) :(A->bool)->A)
                                                           ((coset :A->A->bool)
                                                            (a :A))))))))
                                                     (c :A))))))))
                                              ((((/\) :bool->bool->bool)
                                                ((((IN) :A->(A->bool)->bool)
                                                  (x :A)) (h :A->bool)))
                                               ((((/\) :bool->bool->bool)
                                                 ((((IN) :A->(A->bool)->bool)
                                                   (x' :A))
                                                  (h :A->bool)))
                                                ((((=) :A->A->bool)
                                                  ((((**) :A->A->A)
                                                    (a' :A)) (x' :A)))
                                                 ((((**) :A->A->A)
                                                   (a :A)) (x :A))))))))
                                           ((((/\) :bool->bool->bool)
                                             ((((=) :A->A->bool)
                                               (a' :A)) (a :A)))
                                            ((((=) :A->A->bool)
                                              (x' :A)) (x :A)))) [264]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,263;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "q"),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,264;
                                        !(a:A) (x:A) 
                                            (a':A) 
                                            (x':A).
                                            (a:A) IN (q:A->bool) /\
                                            (a':A) IN (q:A->bool) /\
                                            (x:A) IN (h:A->bool) /\
                                            (x':A) IN (h:A->bool) /\
                                            (a':A) ** (x':A) =
                                            (a:A) ** (x:A)
                                            ==> (a':A) = (a:A) /\
                                                (x':A) = (x:A) [265]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,217;
                                        (!(a:A) (x:A) 
                                             (a':A) 
                                             (x':A).
                                             (a:A) IN (q:A->bool) /\
                                             (a':A) IN (q:A->bool) /\
                                             (x:A) IN (h:A->bool) /\
                                             (x':A) IN (h:A->bool) /\
                                             (a':A) ** (x':A) =
                                             (a:A) ** (x:A)
                                             ==> (a':A) = (a:A) /\
                                                 (x':A) = (x:A))
                                        ==> (CARD:(A->bool)->num)
                                            (g:A->bool) =
                                            (CARD:(A->bool)->num)
                                            (q:A->bool) *
                                            (CARD:(A->bool)->num)
                                            (h:A->bool) [266]
                                        proof
                                          assume !(a:A) (x:A) 
                                                     (a':A) 
                                                     (x':A).
                                                     (a:A) IN
                                                     (q:A->bool) /\
                                                     (a':A) IN
                                                     (q:A->bool) /\
                                                     (x:A) IN
                                                     (h:A->bool) /\
                                                     (x':A) IN
                                                     (h:A->bool) /\
                                                     (a':A) ** (x':A) =
                                                     (a:A) ** (x:A)
                                                     ==> (a':A) = (a:A) /\
                                                         (x':A) = (x:A) [267];
                                          !(x:A).
                                              ((x:A) IN (g:A->bool)) =
                                              (?(p1:A) 
                                                   (p2:A).
                                                   ((x:A) =
                                                   (p1:A) ** (p2:A) /\
                                                   (p1:A) IN
                                                   (q:A->bool)) /\
                                                   (p2:A) IN
                                                   (h:A->bool)) [268]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267;
                                          !(x:A).
                                              ((x:A) IN (g:A->bool)) =
                                              (?(p1:A) 
                                                   (p2:A).
                                                   (x:A) =
                                                   (p1:A) ** (p2:A) /\
                                                   (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1:A) = (a:A) /\
                                                   (p2:A) = (x:A))) [269]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC; ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,268;
                                          !(x:A).
                                              ((x:A) IN (g:A->bool)) =
                                              (?(p1:A) 
                                                   (p2:A).
                                                   (x:A) =
                                                   (p1:A) ** (p2:A) /\
                                                   (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1:A),(p2:A) =
                                                   (a:A),(x:A))) [270]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,269;
                                          !(x:A).
                                              ((x:A) IN (g:A->bool)) =
                                              (?(x':A#A).
                                                   (x:A) =
                                                   (\((a:A),(x:A)).
                                                   (a:A) ** (x:A))
                                                   (x':A#A) /\
                                                   (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (x':A#A) =
                                                   (a:A),(x:A))) [271]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_PAIR_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,270;
                                          (g:A->bool) =
                                          (IMAGE:(A#A->A)->(A#A->bool)->A->bool)
                                          (\((a:A),(x:A)).
                                               (a:A) ** (x:A))
                                          {(a:A),(x:A) | 
                                          (a:A) IN (q:A->bool) /\
                                          (x:A) IN (h:A->bool)} [272]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,271;
                                          !(p1:A) (p1':A) 
                                              (p2:A) 
                                              (p2':A).
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1:A) = (a:A) /\
                                                   (p2:A) = (x:A)) /\
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1':A) = (a:A) /\
                                                   (p2':A) = (x:A)) /\
                                              (p1:A) ** (p2:A) =
                                              (p1':A) ** (p2':A)
                                              ==> (p1:A) = (p1':A) /\
                                                  (p2:A) = (p2':A) [273]
                                          proof
                                            let p1 p1' p2 p2' be A;
                                            !(x':A) (a':A) 
                                                (x:A) 
                                                (a:A).
                                                (p2':A) = (x':A)
                                                ==> (p1':A) = (a':A)
                                                ==> (x':A) IN
                                                    (h:A->bool)
                                                ==> (a':A) IN
                                                    (q:A->bool)
                                                ==> (p2:A) = (x:A)
                                                ==> (p1:A) = (a:A)
                                                ==> (x:A) IN
                                                    (h:A->bool)
                                                ==> (a:A) IN
                                                    (q:A->bool)
                                                ==> (p1:A) ** (p2:A) =
                                                    (p1':A) ** (p2':A)
                                                ==> (p1:A) = (p1':A) /\
                                                    (p2:A) = (p2':A) [274]
                                            proof
                                              let x' a' x a be A;
                                              assume (p2':A) = (x':A) [275];
                                              assume (p1':A) = (a':A) [276];
                                              assume (x':A) IN
                                                     (h:A->bool) [277];
                                              assume (a':A) IN
                                                     (q:A->bool) [278];
                                              assume (p2:A) = (x:A) [279];
                                              assume (p1:A) = (a:A) [280];
                                              assume (x:A) IN
                                                     (h:A->bool) [281];
                                              assume (a:A) IN
                                                     (q:A->bool) [282];
                                              (a:A) ** (x:A) =
                                              (a':A) ** (x':A)
                                              ==> (a:A) = (a':A) /\
                                                  (x:A) = (x':A) [283]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,282,281,280,279,278,277,276,275;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,282,281,280,279,278,277,276,275,283;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,274;
                                          !(p1:A) (p2:A) 
                                              (p1':A) 
                                              (p2':A).
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1:A) = (a:A) /\
                                                   (p2:A) = (x:A)) /\
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1':A) = (a:A) /\
                                                   (p2':A) = (x:A)) /\
                                              (p1:A) ** (p2:A) =
                                              (p1':A) ** (p2':A)
                                              ==> (p1:A) = (p1':A) /\
                                                  (p2:A) = (p2':A) [284]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,273;
                                          !(p1:A) (p2:A) 
                                              (p1':A) 
                                              (p2':A).
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1:A),(p2:A) =
                                                   (a:A),(x:A)) /\
                                              (?(a:A) 
                                                   (x:A).
                                                   ((a:A) IN
                                                   (q:A->bool) /\
                                                   (x:A) IN (h:A->bool)) /\
                                                   (p1':A),(p2':A) =
                                                   (a:A),(x:A)) /\
                                              (p1:A) ** (p2:A) =
                                              (p1':A) ** (p2':A)
                                              ==> (p1:A),(p2:A) =
                                                  (p1':A),(p2':A) [285]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,284;
                                          (((!) :(A#A->bool)->bool)
                                           (\(x :A#A).
                                            (((!) :(A#A->bool)->bool)
                                             (\(y :A#A).
                                              ((((==>) :bool->bool->bool)
                                                ((((/\) :bool->bool->bool)
                                                  ((((IN) :A#A->(A#A->bool)->bool)
                                                    (x :A#A))
                                                   ((GSPEC :(A#A->bool)->A#A->bool)
                                                    (\(v :A#A).
                                                     (((?) :(A->bool)->bool)
                                                      (\(a :A).
                                                       (((?) :(A->bool)->bool)
                                                        (\(x :A).
                                                         ((((SETSPEC :A#A->bool->A#A->bool)
                                                            (v :A#A))
                                                           ((((/\) :bool->bool->bool)
                                                             ((((IN) :A->(A->bool)->bool)
                                                               (a :A))
                                                              (q :A->bool)))
                                                            ((((IN) :A->(A->bool)->bool)
                                                              (x :A))
                                                             (h :A->bool))))
                                                          ((((,) :A->A->A#A)
                                                            (a :A))
                                                           (x :A)))))))))))
                                                 ((((/\) :bool->bool->bool)
                                                   ((((IN) :A#A->(A#A->bool)->bool)
                                                     (y :A#A))
                                                    ((GSPEC :(A#A->bool)->A#A->bool)
                                                     (\(v :A#A).
                                                      (((?) :(A->bool)->bool)
                                                       (\(a :A).
                                                        (((?) :(A->bool)->bool)
                                                         (\(x :A).
                                                          ((((SETSPEC :A#A->bool->A#A->bool)
                                                             (v :A#A))
                                                            ((((/\) :bool->bool->bool)
                                                              ((((IN) :A->(A->bool)->bool)
                                                                (a :A))
                                                               (q :A->bool)))
                                                             ((((IN) :A->(A->bool)->bool)
                                                               (x :A))
                                                              (h :A->bool))))
                                                           ((((,) :A->A->A#A)
                                                             (a :A))
                                                            (x :A)))))))))))
                                                  ((((=) :A->A->bool)
                                                    (((GABS :((A#A->A)->bool)->A#A->A)
                                                      (\(f :A#A->A).
                                                       (((!) :(A->bool)->bool)
                                                        (\(a :A).
                                                         (((!) :(A->bool)->bool)
                                                          (\(x :A).
                                                           (((GEQ :A->A->bool)
                                                             ((f :A#A->A)
                                                              ((((,) :A->A->A#A)
                                                                (a :A))
                                                               (x :A))))
                                                            ((((**) :A->A->A)
                                                              (a :A))
                                                             (x :A)))))))))
                                                     (x :A#A)))
                                                   (((GABS :((A#A->A)->bool)->A#A->A)
                                                     (\(f :A#A->A).
                                                      (((!) :(A->bool)->bool)
                                                       (\(a :A).
                                                        (((!) :(A->bool)->bool)
                                                         (\(x :A).
                                                          (((GEQ :A->A->bool)
                                                            ((f :A#A->A)
                                                             ((((,) :A->A->A#A)
                                                               (a :A))
                                                              (x :A))))
                                                           ((((**) :A->A->A)
                                                             (a :A))
                                                            (x :A)))))))))
                                                    (y :A#A))))))
                                               ((((=) :A#A->A#A->bool)
                                                 (x :A#A)) (y :A#A))))))) [286]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,285;
                                          (FINITE:(A->bool)->bool)
                                          (g:A->bool) /\
                                          (q:A->bool) SUBSET
                                          (g:A->bool) [287]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET]),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267;
                                          ?(t:A->bool).
                                              (FINITE:(A->bool)->bool)
                                              (t:A->bool) /\
                                              (q:A->bool) SUBSET
                                              (t:A->bool) [288]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "g:A->bool")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,287;
                                          (FINITE:(A->bool)->bool)
                                          (q:A->bool) [289]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,288;
                                          (FINITE:(A->bool)->bool)
                                          (q:A->bool) /\
                                          (FINITE:(A->bool)->bool)
                                          (h:A->bool) [290]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,289,29;
                                          (FINITE:(A#A->bool)->bool)
                                          {(a:A),(x:A) | 
                                          (a:A) IN (q:A->bool) /\
                                          (x:A) IN (h:A->bool)} [291]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_PRODUCT),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,290;
                                          ((((/\) :bool->bool->bool)
                                            (((!) :(A#A->bool)->bool)
                                             (\(x :A#A).
                                              (((!) :(A#A->bool)->bool)
                                               (\(y :A#A).
                                                ((((==>) :bool->bool->bool)
                                                  ((((/\) :bool->bool->bool)
                                                    ((((IN) :A#A->(A#A->bool)->bool)
                                                      (x :A#A))
                                                     ((GSPEC :(A#A->bool)->A#A->bool)
                                                      (\(v :A#A).
                                                       (((?) :(A->bool)->bool)
                                                        (\(a :A).
                                                         (((?) :(A->bool)->bool)
                                                          (\(x :A).
                                                           ((((SETSPEC :A#A->bool->A#A->bool)
                                                              (v :A#A))
                                                             ((((/\) :bool->bool->bool)
                                                               ((((IN) :A->(A->bool)->bool)
                                                                (a :A))
                                                                (q :A->bool)))
                                                              ((((IN) :A->(A->bool)->bool)
                                                                (x :A))
                                                               (h :A->bool))))
                                                            ((((,) :A->A->A#A)
                                                              (a :A))
                                                             (x :A)))))))))))
                                                   ((((/\) :bool->bool->bool)
                                                     ((((IN) :A#A->(A#A->bool)->bool)
                                                       (y :A#A))
                                                      ((GSPEC :(A#A->bool)->A#A->bool)
                                                       (\(v :A#A).
                                                        (((?) :(A->bool)->bool)
                                                         (\(a :A).
                                                          (((?) :(A->bool)->bool)
                                                           (\(x :A).
                                                            ((((SETSPEC :A#A->bool->A#A->bool)
                                                               (v :A#A))
                                                              ((((/\) :bool->bool->bool)
                                                                ((((IN) :A->(A->bool)->bool)
                                                                (a :A))
                                                                (q :A->bool)))
                                                               ((((IN) :A->(A->bool)->bool)
                                                                (x :A))
                                                                (h :A->bool))))
                                                             ((((,) :A->A->A#A)
                                                               (a :A))
                                                              (x :A)))))))))))
                                                    ((((=) :A->A->bool)
                                                      (((GABS :((A#A->A)->bool)->A#A->A)
                                                        (\(f :A#A->A).
                                                         (((!) :(A->bool)->bool)
                                                          (\(a :A).
                                                           (((!) :(A->bool)->bool)
                                                            (\(x :A).
                                                             (((GEQ :A->A->bool)
                                                               ((f :A#A->A)
                                                                ((((,) :A->A->A#A)
                                                                (a :A))
                                                                (x :A))))
                                                              ((((**) :A->A->A)
                                                                (a :A))
                                                               (x :A)))))))))
                                                       (x :A#A)))
                                                     (((GABS :((A#A->A)->bool)->A#A->A)
                                                       (\(f :A#A->A).
                                                        (((!) :(A->bool)->bool)
                                                         (\(a :A).
                                                          (((!) :(A->bool)->bool)
                                                           (\(x :A).
                                                            (((GEQ :A->A->bool)
                                                              ((f :A#A->A)
                                                               ((((,) :A->A->A#A)
                                                                (a :A))
                                                                (x :A))))
                                                             ((((**) :A->A->A)
                                                               (a :A))
                                                              (x :A)))))))))
                                                      (y :A#A))))))
                                                 ((((=) :A#A->A#A->bool)
                                                   (x :A#A)) (y :A#A))))))))
                                           ((FINITE :(A#A->bool)->bool)
                                            ((GSPEC :(A#A->bool)->A#A->bool)
                                             (\(v :A#A).
                                              (((?) :(A->bool)->bool)
                                               (\(a :A).
                                                (((?) :(A->bool)->bool)
                                                 (\(x :A).
                                                  ((((SETSPEC :A#A->bool->A#A->bool)
                                                     (v :A#A))
                                                    ((((/\) :bool->bool->bool)
                                                      ((((IN) :A->(A->bool)->bool)
                                                        (a :A))
                                                       (q :A->bool)))
                                                     ((((IN) :A->(A->bool)->bool)
                                                       (x :A))
                                                      (h :A->bool))))
                                                   ((((,) :A->A->A#A)
                                                     (a :A)) (x :A))))))))))) [292]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,286,291;
                                          ((((=) :num->num->bool)
                                            ((CARD :(A->bool)->num)
                                             (((IMAGE :(A#A->A)->(A#A->bool)->A->bool)
                                               ((GABS :((A#A->A)->bool)->A#A->A)
                                                (\(f :A#A->A).
                                                 (((!) :(A->bool)->bool)
                                                  (\(a :A).
                                                   (((!) :(A->bool)->bool)
                                                    (\(x :A).
                                                     (((GEQ :A->A->bool)
                                                       ((f :A#A->A)
                                                        ((((,) :A->A->A#A)
                                                          (a :A))
                                                         (x :A))))
                                                      ((((**) :A->A->A)
                                                        (a :A)) (x :A))))))))))
                                              ((GSPEC :(A#A->bool)->A#A->bool)
                                               (\(v :A#A).
                                                (((?) :(A->bool)->bool)
                                                 (\(a :A).
                                                  (((?) :(A->bool)->bool)
                                                   (\(x :A).
                                                    ((((SETSPEC :A#A->bool->A#A->bool)
                                                       (v :A#A))
                                                      ((((/\) :bool->bool->bool)
                                                        ((((IN) :A->(A->bool)->bool)
                                                          (a :A))
                                                         (q :A->bool)))
                                                       ((((IN) :A->(A->bool)->bool)
                                                         (x :A))
                                                        (h :A->bool))))
                                                     ((((,) :A->A->A#A)
                                                       (a :A)) (x :A))))))))))))
                                           ((CARD :(A#A->bool)->num)
                                            ((GSPEC :(A#A->bool)->A#A->bool)
                                             (\(v :A#A).
                                              (((?) :(A->bool)->bool)
                                               (\(a :A).
                                                (((?) :(A->bool)->bool)
                                                 (\(x :A).
                                                  ((((SETSPEC :A#A->bool->A#A->bool)
                                                     (v :A#A))
                                                    ((((/\) :bool->bool->bool)
                                                      ((((IN) :A->(A->bool)->bool)
                                                        (a :A))
                                                       (q :A->bool)))
                                                     ((((IN) :A->(A->bool)->bool)
                                                       (x :A))
                                                      (h :A->bool))))
                                                   ((((,) :A->A->A#A)
                                                     (a :A)) (x :A))))))))))) [293]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,292;
                                          (CARD:(A#A->bool)->num)
                                          {(a:A),(x:A) | 
                                          (a:A) IN (q:A->bool) /\
                                          (x:A) IN (h:A->bool)} =
                                          (CARD:(A->bool)->num)
                                          (q:A->bool) *
                                          (CARD:(A->bool)->num)
                                          (h:A->bool) [294]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PRODUCT),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,290;
                                          ((((/\) :bool->bool->bool)
                                            ((((=) :num->num->bool)
                                              ((CARD :(A->bool)->num)
                                               (((IMAGE :(A#A->A)->(A#A->bool)->A->bool)
                                                 ((GABS :((A#A->A)->bool)->A#A->A)
                                                  (\(f :A#A->A).
                                                   (((!) :(A->bool)->bool)
                                                    (\(a :A).
                                                     (((!) :(A->bool)->bool)
                                                      (\(x :A).
                                                       (((GEQ :A->A->bool)
                                                         ((f :A#A->A)
                                                          ((((,) :A->A->A#A)
                                                            (a :A))
                                                           (x :A))))
                                                        ((((**) :A->A->A)
                                                          (a :A))
                                                         (x :A))))))))))
                                                ((GSPEC :(A#A->bool)->A#A->bool)
                                                 (\(v :A#A).
                                                  (((?) :(A->bool)->bool)
                                                   (\(a :A).
                                                    (((?) :(A->bool)->bool)
                                                     (\(x :A).
                                                      ((((SETSPEC :A#A->bool->A#A->bool)
                                                         (v :A#A))
                                                        ((((/\) :bool->bool->bool)
                                                          ((((IN) :A->(A->bool)->bool)
                                                            (a :A))
                                                           (q :A->bool)))
                                                         ((((IN) :A->(A->bool)->bool)
                                                           (x :A))
                                                          (h :A->bool))))
                                                       ((((,) :A->A->A#A)
                                                         (a :A))
                                                        (x :A))))))))))))
                                             ((CARD :(A#A->bool)->num)
                                              ((GSPEC :(A#A->bool)->A#A->bool)
                                               (\(v :A#A).
                                                (((?) :(A->bool)->bool)
                                                 (\(a :A).
                                                  (((?) :(A->bool)->bool)
                                                   (\(x :A).
                                                    ((((SETSPEC :A#A->bool->A#A->bool)
                                                       (v :A#A))
                                                      ((((/\) :bool->bool->bool)
                                                        ((((IN) :A->(A->bool)->bool)
                                                          (a :A))
                                                         (q :A->bool)))
                                                       ((((IN) :A->(A->bool)->bool)
                                                         (x :A))
                                                        (h :A->bool))))
                                                     ((((,) :A->A->A#A)
                                                       (a :A)) (x :A))))))))))))
                                           ((((=) :num->num->bool)
                                             ((CARD :(A#A->bool)->num)
                                              ((GSPEC :(A#A->bool)->A#A->bool)
                                               (\(v :A#A).
                                                (((?) :(A->bool)->bool)
                                                 (\(a :A).
                                                  (((?) :(A->bool)->bool)
                                                   (\(x :A).
                                                    ((((SETSPEC :A#A->bool->A#A->bool)
                                                       (v :A#A))
                                                      ((((/\) :bool->bool->bool)
                                                        ((((IN) :A->(A->bool)->bool)
                                                          (a :A))
                                                         (q :A->bool)))
                                                       ((((IN) :A->(A->bool)->bool)
                                                         (x :A))
                                                        (h :A->bool))))
                                                     ((((,) :A->A->A#A)
                                                       (a :A)) (x :A)))))))))))
                                            ((((*) :num->num->num)
                                              ((CARD :(A->bool)->num)
                                               (q :A->bool)))
                                             ((CARD :(A->bool)->num)
                                              (h :A->bool))))) [295]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,293,294;
                                          ?(y:num).
                                              (CARD:(A->bool)->num)
                                              ((IMAGE:(A#A->A)->(A#A->bool)->A->bool)
                                               (\((a:A),(x:A)).
                                                   (a:A) ** (x:A))
                                              {(a:A),(x:A) | 
                                              (a:A) IN (q:A->bool) /\
                                              (x:A) IN (h:A->bool)}) =
                                              (y:num) /\
                                              (y:num) =
                                              (CARD:(A->bool)->num)
                                              (q:A->bool) *
                                              (CARD:(A->bool)->num)
                                              (h:A->bool) [296]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {(a:A,x:A) | a IN q /\\ x IN h}")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,295;
                                          (CARD:(A->bool)->num)
                                          ((IMAGE:(A#A->A)->(A#A->bool)->A->bool)
                                           (\((a:A),(x:A)).
                                                (a:A) ** (x:A))
                                          {(a:A),(x:A) | 
                                          (a:A) IN (q:A->bool) /\
                                          (x:A) IN (h:A->bool)}) =
                                          (CARD:(A->bool)->num)
                                          (q:A->bool) *
                                          (CARD:(A->bool)->num)
                                          (h:A->bool) [297]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,296;
                                          (CARD:(A->bool)->num)
                                          (g:A->bool) =
                                          (CARD:(A->bool)->num)
                                          (q:A->bool) *
                                          (CARD:(A->bool)->num)
                                          (h:A->bool) [298]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "g = IMAGE (\\(a:A,x:A). (a ** x):A) {(a,x) | a IN q /\\ x IN h}")
  SUBST1_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,272,297;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,267,298;
                                        (CARD:(A->bool)->num)
                                        (g:A->bool) =
                                        (CARD:(A->bool)->num)
                                        (q:A->bool) *
                                        (CARD:(A->bool)->num)
                                        (h:A->bool) [299]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a:A x:A a' x'. a IN q /\\ a' IN q /\\ x IN h /\\ x' IN h /\\\n                    ((a' ** x') :A = a ** x) ==> (a' = a) /\\ (x' = x)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,265,266;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,216,299;
                                      (CARD:(A->bool)->num) (g:A->bool) =
                                      (CARD:(A->bool)->num) (q:A->bool) *
                                      (CARD:(A->bool)->num) (h:A->bool) [300]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. a IN q ==> a IN g") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,208,215;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,207,300;
                                    (CARD:(A->bool)->num) (g:A->bool) =
                                    (CARD:(A->bool)->num) (q:A->bool) *
                                    (CARD:(A->bool)->num) (h:A->bool) [301]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. a IN g ==> (@)(coset a):A IN (coset a)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,201,206;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,200,301;
                                  (CARD:(A->bool)->num) (g:A->bool) =
                                  (CARD:(A->bool)->num) (q:A->bool) *
                                  (CARD:(A->bool)->num) (h:A->bool) [302]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a:A b. a IN coset(b) /\\ b IN g ==> (coset a = coset b)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,198,199;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,195,302;
                                (CARD:(A->bool)->num) (g:A->bool) =
                                (CARD:(A->bool)->num) (q:A->bool) *
                                (CARD:(A->bool)->num) (h:A->bool) [303]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A b:A. a IN coset(b) ==> a IN g") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,193,194;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,190,303;
                              (CARD:(A->bool)->num) (g:A->bool) =
                              (CARD:(A->bool)->num) (q:A->bool) *
                              (CARD:(A->bool)->num) (h:A->bool) [304]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a:A b c. a IN coset(b) /\\ b IN coset(c) /\\ c IN g ==> a IN coset(c)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,188,189;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,175,304;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a:A b. a IN g /\\ b IN g /\\ a IN coset(b) ==> b IN coset(a)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,160,173,174;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,158,159;
                        ((((==>) :bool->bool->bool)
                          (((!) :(A->bool)->bool)
                           (\(b :A).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (b :A))
                               (g :A->bool)))
                             (((?) :(A->bool)->bool)
                              (\(a :A).
                               (((?) :(A->bool)->bool)
                                (\(x :A).
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (a :A))
                                    ((GSPEC :(A->bool)->A->bool)
                                     (\(v :A).
                                      (((?) :(A->bool)->bool)
                                       (\(c :A).
                                        ((((SETSPEC :A->bool->A->bool)
                                           (v :A))
                                          (((?) :(A->bool)->bool)
                                           (\(a :A).
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :A->(A->bool)->bool)
                                              (a :A)) (g :A->bool)))
                                             ((((=) :A->A->bool)
                                              (c :A))
                                              (((@) :(A->bool)->A)
                                              ((coset :A->A->bool)
                                              (a :A)))))))) (c :A))))))))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (x :A)) (h :A->bool)))
                                   ((((=) :A->A->bool) (b :A))
                                    ((((**) :A->A->A) (a :A)) (x :A)))))))))))))
                         ((((=) :num->num->bool)
                           ((CARD :(A->bool)->num) (g :A->bool)))
                          ((((*) :num->num->num)
                            ((CARD :(A->bool)->num)
                             ((GSPEC :(A->bool)->A->bool)
                              (\(v :A).
                               (((?) :(A->bool)->bool)
                                (\(c :A).
                                 ((((SETSPEC :A->bool->A->bool) (v :A))
                                   (((?) :(A->bool)->bool)
                                    (\(a :A).
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :A->(A->bool)->bool)
                                         (a :A)) (g :A->bool)))
                                      ((((=) :A->A->bool) (c :A))
                                       (((@) :(A->bool)->A)
                                        ((coset :A->A->bool) (a :A))))))))
                                  (c :A))))))))
                           ((CARD :(A->bool)->num) (h :A->bool))))) [305]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "q = {c:A | ?a:A. a IN g /\\ (c = (@)(coset a))}")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,157;
                        ((((/\) :bool->bool->bool)
                          (((!) :(A->bool)->bool)
                           (\(b :A).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (b :A))
                               (g :A->bool)))
                             (((?) :(A->bool)->bool)
                              (\(a :A).
                               (((?) :(A->bool)->bool)
                                (\(x :A).
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (a :A))
                                    ((GSPEC :(A->bool)->A->bool)
                                     (\(v :A).
                                      (((?) :(A->bool)->bool)
                                       (\(c :A).
                                        ((((SETSPEC :A->bool->A->bool)
                                           (v :A))
                                          (((?) :(A->bool)->bool)
                                           (\(a :A).
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :A->(A->bool)->bool)
                                              (a :A)) (g :A->bool)))
                                             ((((=) :A->A->bool)
                                              (c :A))
                                              (((@) :(A->bool)->A)
                                              ((coset :A->A->bool)
                                              (a :A)))))))) (c :A))))))))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (x :A)) (h :A->bool)))
                                   ((((=) :A->A->bool) (b :A))
                                    ((((**) :A->A->A) (a :A)) (x :A)))))))))))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(A->bool)->bool)
                            (\(b :A).
                             ((((==>) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (b :A))
                                (g :A->bool)))
                              (((?) :(A->bool)->bool)
                               (\(a :A).
                                (((?) :(A->bool)->bool)
                                 (\(x :A).
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (a :A))
                                     ((GSPEC :(A->bool)->A->bool)
                                      (\(v :A).
                                       (((?) :(A->bool)->bool)
                                        (\(c :A).
                                         ((((SETSPEC :A->bool->A->bool)
                                            (v :A))
                                           (((?) :(A->bool)->bool)
                                            (\(a :A).
                                             ((((/\) :bool->bool->bool)
                                              ((((IN) :A->(A->bool)->bool)
                                              (a :A)) (g :A->bool)))
                                              ((((=) :A->A->bool)
                                              (c :A))
                                              (((@) :(A->bool)->A)
                                              ((coset :A->A->bool)
                                              (a :A)))))))) (c :A))))))))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (x :A)) (h :A->bool)))
                                    ((((=) :A->A->bool) (b :A))
                                     ((((**) :A->A->A) (a :A)) (x :A)))))))))))))
                          ((((=) :num->num->bool)
                            ((CARD :(A->bool)->num) (g :A->bool)))
                           ((((*) :num->num->num)
                             ((CARD :(A->bool)->num)
                              ((GSPEC :(A->bool)->A->bool)
                               (\(v :A).
                                (((?) :(A->bool)->bool)
                                 (\(c :A).
                                  ((((SETSPEC :A->bool->A->bool)
                                     (v :A))
                                    (((?) :(A->bool)->bool)
                                     (\(a :A).
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :A->(A->bool)->bool)
                                          (a :A)) (g :A->bool)))
                                       ((((=) :A->A->bool) (c :A))
                                        (((@) :(A->bool)->A)
                                         ((coset :A->A->bool) (a :A))))))))
                                   (c :A))))))))
                            ((CARD :(A->bool)->num) (h :A->bool)))))) [306]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,133,305;
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((CARD :(A->bool)->num) (g :A->bool)))
                           ((((*) :num->num->num)
                             ((CARD :(A->bool)->num)
                              ((GSPEC :(A->bool)->A->bool)
                               (\(v :A).
                                (((?) :(A->bool)->bool)
                                 (\(c :A).
                                  ((((SETSPEC :A->bool->A->bool)
                                     (v :A))
                                    (((?) :(A->bool)->bool)
                                     (\(a :A).
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :A->(A->bool)->bool)
                                          (a :A)) (g :A->bool)))
                                       ((((=) :A->A->bool) (c :A))
                                        (((@) :(A->bool)->A)
                                         ((coset :A->A->bool) (a :A))))))))
                                   (c :A))))))))
                            ((CARD :(A->bool)->num) (h :A->bool)))))
                         (((!) :(A->bool)->bool)
                          (\(b :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (b :A))
                              (g :A->bool)))
                            (((?) :(A->bool)->bool)
                             (\(a :A).
                              (((?) :(A->bool)->bool)
                               (\(x :A).
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (a :A))
                                   ((GSPEC :(A->bool)->A->bool)
                                    (\(v :A).
                                     (((?) :(A->bool)->bool)
                                      (\(c :A).
                                       ((((SETSPEC :A->bool->A->bool)
                                          (v :A))
                                         (((?) :(A->bool)->bool)
                                          (\(a :A).
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :A->(A->bool)->bool)
                                              (a :A)) (g :A->bool)))
                                            ((((=) :A->A->bool) (c :A))
                                             (((@) :(A->bool)->A)
                                              ((coset :A->A->bool)
                                              (a :A)))))))) (c :A))))))))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (x :A))
                                    (h :A->bool)))
                                  ((((=) :A->A->bool) (b :A))
                                   ((((**) :A->A->A) (a :A)) (x :A))))))))))))) [307]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> b /\\ a"))),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,306;
                        ?(q:A->bool).
                            (CARD:(A->bool)->num) (g:A->bool) =
                            (CARD:(A->bool)->num) (q:A->bool) *
                            (CARD:(A->bool)->num) (h:A->bool) /\
                            (!(b:A).
                                 (b:A) IN (g:A->bool)
                                 ==> 
                                 (?(a:A) 
                                 (x:A).
                                 (a:A) IN (q:A->bool) /\
                                 (x:A) IN (h:A->bool) /\
                                 (b:A) = (a:A) ** (x:A))) [308]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{c:A | ?a:A. a IN g /\\ (c = (@)(coset a))}")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,307;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,132,308;
                      ?(q:A->bool).
                          (CARD:(A->bool)->num) (g:A->bool) =
                          (CARD:(A->bool)->num) (q:A->bool) *
                          (CARD:(A->bool)->num) (h:A->bool) /\
                          (!(b:A).
                               (b:A) IN (g:A->bool)
                               ==> 
                               (?(a:A) 
                               (x:A).
                               (a:A) IN (q:A->bool) /\
                               (x:A) IN (h:A->bool) /\
                               (b:A) = (a:A) ** (x:A))) [309]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a b. a IN g /\\ b IN g\n          ==> ((coset:A->A->bool) a = coset b) \\/\n              ((coset a) INTER (coset b) = {})")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,130,131;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,72,309;
                    ?(q:A->bool).
                        (CARD:(A->bool)->num) (g:A->bool) =
                        (CARD:(A->bool)->num) (q:A->bool) *
                        (CARD:(A->bool)->num) (h:A->bool) /\
                        (!(b:A).
                             (b:A) IN (g:A->bool)
                             ==> 
                             (?(a:A) 
                             (x:A).
                             (a:A) IN (q:A->bool) /\
                             (x:A) IN (h:A->bool) /\
                             (b:A) = (a:A) ** (x:A))) [310]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A. x IN g ==> (i(i(x)) = x)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,67,71;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,66,310;
                  ?(q:A->bool).
                      (CARD:(A->bool)->num) (g:A->bool) =
                      (CARD:(A->bool)->num) (q:A->bool) *
                      (CARD:(A->bool)->num) (h:A->bool) /\
                      (!(b:A).
                           (b:A) IN (g:A->bool)
                           ==> 
                           (?(a:A) 
                           (x:A).
                           (a:A) IN (q:A->bool) /\
                           (x:A) IN (h:A->bool) /\
                           (b:A) = (a:A) ** (x:A))) [311]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x:A y. x IN g /\\ y IN g ==> (i(x ** y) = i(y) ** i(x))")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,64,65;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,55,311;
                ?(q:A->bool).
                    (CARD:(A->bool)->num) (g:A->bool) =
                    (CARD:(A->bool)->num) (q:A->bool) *
                    (CARD:(A->bool)->num) (h:A->bool) /\
                    (!(b:A).
                         (b:A) IN (g:A->bool)
                         ==> 
                         (?(a:A) 
                         (x:A).
                         (a:A) IN (q:A->bool) /\
                         (x:A) IN (h:A->bool) /\
                         (b:A) = (a:A) ** (x:A))) [312] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a:A. a IN g ==> (CARD(coset a :A->bool) = CARD(h:A->bool))")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,46,54;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,45,312;
              ?(q:A->bool).
                  (CARD:(A->bool)->num) (g:A->bool) =
                  (CARD:(A->bool)->num) (q:A->bool) *
                  (CARD:(A->bool)->num) (h:A->bool) /\
                  (!(b:A).
                       (b:A) IN (g:A->bool)
                       ==> 
                       (?(a:A) 
                       (x:A).
                       (a:A) IN (q:A->bool) /\
                       (x:A) IN (h:A->bool) /\
                       (b:A) = (a:A) ** (x:A))) [313] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a:A x:A y. a IN g /\\ x IN g /\\ y IN g /\\ ((a ** x) :A = a ** y)\n                ==> (x = y)")
  ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,43,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,35,313;
            ?(q:A->bool).
                (CARD:(A->bool)->num) (g:A->bool) =
                (CARD:(A->bool)->num) (q:A->bool) *
                (CARD:(A->bool)->num) (h:A->bool) /\
                (!(b:A).
                     (b:A) IN (g:A->bool)
                     ==> 
                     (?(a:A) 
                     (x:A).
                     (a:A) IN (q:A->bool) /\
                     (x:A) IN (h:A->bool) /\
                     (b:A) = (a:A) ** (x:A))) [314]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a. FINITE((coset:A->A->bool) a)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,30,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,29,314;
          ?(q:A->bool).
              (CARD:(A->bool)->num) (g:A->bool) =
              (CARD:(A->bool)->num) (q:A->bool) *
              (CARD:(A->bool)->num) (h:A->bool) /\
              (!(b:A).
                   (b:A) IN (g:A->bool)
                   ==> 
                   (?(a:A) 
                   (x:A).
                   (a:A) IN (q:A->bool) /\
                   (x:A) IN (h:A->bool) /\
                   (b:A) = (a:A) ** (x:A))) [315]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(h:A->bool)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,27,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,26,315;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. a IN g ==> a IN (coset a)") ASSUME_TAC),17,16,15,14,13,12,11,10,9,8,7,6,5,4,19,20,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "coset = \\a:A. {b:A | b IN g /\\ (?x:A. x IN h /\\ (b = a ** x))}")),17,16,15,14,13,12,11,10,9,8,7,6,5,4,18;
    ((e:A) IN (g:A->bool) /\
     (!(x:A). (x:A) IN (g:A->bool) ==> (i:A->A) (x:A) IN (g:A->bool)) /\
     (!(x:A) (y:A).
          (x:A) IN (g:A->bool) /\ (y:A) IN (g:A->bool)
          ==> 
          (x:A) ** (y:A) IN (g:A->bool)) /\
     (!(x:A) (y:A) 
          (z:A).
          (x:A) IN (g:A->bool) /\
          (y:A) IN (g:A->bool) /\
          (z:A) IN (g:A->bool)
          ==> 
          (x:A) ** (y:A) ** (z:A) = ((x:A) ** (y:A)) ** (z:A)) /\
     (!(x:A).
          (x:A) IN (g:A->bool)
          ==> 
          (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A)) /\
     (!(x:A).
          (x:A) IN (g:A->bool)
          ==> 
          (x:A) ** (i:A->A) (x:A) = (e:A) /\
          (i:A->A) (x:A) ** (x:A) = (e:A))) /\
    ((!(x:A). (x:A) IN (h:A->bool) ==> (x:A) IN (g:A->bool)) /\
     (e:A) IN (h:A->bool) /\
     (!(x:A). (x:A) IN (h:A->bool) ==> (i:A->A) (x:A) IN (h:A->bool)) /\
     (!(x:A) (y:A).
          (x:A) IN (h:A->bool) /\ (y:A) IN (h:A->bool)
          ==> 
          (x:A) ** (y:A) IN (h:A->bool)) /\
     (!(x:A) (y:A) 
          (z:A).
          (x:A) IN (h:A->bool) /\
          (y:A) IN (h:A->bool) /\
          (z:A) IN (h:A->bool)
          ==> 
          (x:A) ** (y:A) ** (z:A) = ((x:A) ** (y:A)) ** (z:A)) /\
     (!(x:A).
          (x:A) IN (h:A->bool)
          ==> 
          (x:A) ** (e:A) = (x:A) /\ (e:A) ** (x:A) = (x:A)) /\
     (!(x:A).
          (x:A) IN (h:A->bool)
          ==> 
          (x:A) ** (i:A->A) (x:A) = (e:A) /\
          (i:A->A) (x:A) ** (x:A) = (e:A))) /\
    (FINITE:(A->bool)->bool) (g:A->bool)
    ==> (?(q:A->bool).
             (CARD:(A->bool)->num) (g:A->bool) =
             (CARD:(A->bool)->num) (q:A->bool) *
             (CARD:(A->bool)->num) (h:A->bool) /\
             (!(b:A).
             (b:A) IN (g:A->bool)
             ==> 
             (?(a:A) 
             (x:A).
             (a:A) IN (q:A->bool) /\
             (x:A) IN (h:A->bool) /\
             (b:A) = (a:A) ** (x:A)))) [316]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [group; subgroup; SUBSET]),316;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Traditional statement is only part of this.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_LAGRANGE = Miz3_inline.prove
 (`!g h ( ** ) i e.
        group (g,( ** ),i,e:A) /\ subgroup h (g,( ** ),i,e) /\ FINITE g
        ==> (CARD h) divides (CARD g)`,
  ("@binding:100/lagrange.ml:250:4:GROUP_LAGRANGE:0", {miz|!(g:A->bool) (h:A->bool) (v:A->A->A) (i:A->A) (e:A).
    (group:(A->bool)#(A->A->A)#(A->A)#A->bool)
    ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
    (subgroup:(A->bool)->(A->bool)#(A->A->A)#(A->A)#A->bool)
    (h:A->bool)
    ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
    (FINITE:(A->bool)->bool) (g:A->bool)
    ==> (num_divides:num->num->bool)
        ((CARD:(A->bool)->num) (h:A->bool))
        ((CARD:(A->bool)->num) (g:A->bool)) [1]
proof
  !(v:A->A->A) (i:A->A) (e:A) (h:A->bool) (g:A->bool).
      (group:(A->bool)#(A->A->A)#(A->A)#A->bool)
      ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
      (subgroup:(A->bool)->(A->bool)#(A->A->A)#(A->A)#A->bool)
      (h:A->bool)
      ((g:A->bool),(v:A->A->A),(i:A->A),(e:A)) /\
      (FINITE:(A->bool)->bool) (g:A->bool)
      ==> (num_divides:num->num->bool)
          ((CARD:(A->bool)->num) (h:A->bool))
          ((CARD:(A->bool)->num) (g:A->bool)) [2]
  proof
    let ** be A->A->A;
    let i be A->A;
    let e be A;
    let h g be A->bool;
    (?(q:A->bool).
     (CARD:(A->bool)->num) (g:A->bool) =
     (CARD:(A->bool)->num) (q:A->bool) *
     (CARD:(A->bool)->num) (h:A->bool) /\
     (!(b:A).
          (b:A) IN (g:A->bool)
          ==> (?(a:A) (x:A).
                   (a:A) IN (q:A->bool) /\
                   (x:A) IN (h:A->bool) /\
                   (b:A) = (a:A) ** (x:A))))
    ==> (num_divides:num->num->bool) ((CARD:(A->bool)->num) (h:A->bool))
    ((CARD:(A->bool)->num) (g:A->bool)) [3]
      by MESON_TAC [DIVIDES_LMUL; DIVIDES_REFL];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP GROUP_LAGRANGE_COSETS))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

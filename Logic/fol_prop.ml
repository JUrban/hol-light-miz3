(* ========================================================================= *)
(* Propositional logic as subsystem of FOL, leading to compactness.          *)
(* ========================================================================= *)

let pholds = new_recursive_definition form_RECURSION
  `(pholds v False <=> F) /\
   (pholds v (Atom p l) <=> v (Atom p l)) /\
   (pholds v (q --> r) <=> pholds v q ==> pholds v r) /\
   (pholds v (!!x q) <=> v (!!x q))`;;

let PHOLDS = Miz3_inline.prove
 (`(pholds v False <=> F) /\
   (pholds v True <=> T) /\
   (pholds v (Atom p l) <=> v (Atom p l)) /\
   (pholds v (Not q) <=> ~(pholds v q)) /\
   (pholds v (q || r) <=> pholds v q \/ pholds v r) /\
   (pholds v (q && r) <=> pholds v q /\ pholds v r) /\
   (pholds v (q --> r) <=> pholds v q ==> pholds v r) /\
   (pholds v (q <-> r) <=> (pholds v q = pholds v r))`,
  ("@binding:Logic/fol_prop.ml:11:4:PHOLDS:0", {miz|parameter p be num;
parameter l be (term)list;
parameter q r be form;
parameter v be form->bool;
(pholds v False <=> false) /\
(pholds v True <=> true) /\
(pholds v (Atom p l) <=> v (Atom p l)) /\
(pholds v (Not q) <=> ~pholds v q) /\
(pholds v (q || r) <=> pholds v q \/ pholds v r) /\
(pholds v (q && r) <=> pholds v q /\ pholds v r) /\
(pholds v (q --> r) <=> pholds v q ==> pholds v r) /\
(pholds v (q <-> r) <=> pholds v q <=> pholds v r)
proof
  ((pholds v q ==> pholds v r) ==> pholds v r <=>
   pholds v q \/ pholds v r) /\
  (~((~pholds v q ==> ~pholds v r) ==> ~pholds v r) <=>
   pholds v q /\ pholds v r) /\
  (~((~(pholds v q ==> pholds v r) ==> ~(pholds v r ==> pholds v q))
     ==> ~(pholds v r ==> pholds v q)) <=>
   pholds v q <=>
   pholds v r) [sufficient] by CONV_TAC TAUT;
qed by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; pholds], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Propositional satisfaction.                                               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("psatisfies",(10,"right"));;

let psatisfies = new_definition
  `v psatisfies s <=> !p. p IN s ==> pholds v p`;;

let psatisfiable = new_definition
  `psatisfiable s <=> ?v. !p. p IN s ==> pholds v p`;;

let PSATISFIABLE_MONO = Miz3_inline.prove
 (`!A B. psatisfiable A /\ B SUBSET A ==> psatisfiable B`,
  ("@binding:Logic/fol_prop.ml:36:4:PSATISFIABLE_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (psatisfiable:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (psatisfiable:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (?(v:form->bool).
           !(p:form).
               (p:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN (B:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)) [2] by MESON_TAC [SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfiable]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extensibility of finitely satisfiable set.                                *)
(* ------------------------------------------------------------------------- *)

let finsat = new_definition
  `finsat A <=> !B. B SUBSET A /\ FINITE(B) ==> psatisfiable B`;;

let FINSAT_MONO = Miz3_inline.prove
 (`!A B. finsat A /\ B SUBSET A ==> finsat B`,
  ("@binding:Logic/fol_prop.ml:47:4:FINSAT_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (finsat:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (finsat:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (!(B:form->bool).
           (B:form->bool) SUBSET (A:form->bool) /\
           (FINITE:(form->bool)->bool) (B:form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B:form->bool)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (!(B':form->bool).
               (B':form->bool) SUBSET (B:form->bool) /\
               (FINITE:(form->bool)->bool) (B':form->bool)
               ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [2]
    by MESON_TAC [SUBSET_TRANS; FINITE_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let SATISFIABLE_MONO = Miz3_inline.prove
 (`!A B. psatisfiable A /\ B SUBSET A ==> psatisfiable B`,
  ("@binding:Logic/fol_prop.ml:51:4:SATISFIABLE_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (psatisfiable:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (psatisfiable:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (?(v:form->bool).
           !(p:form).
               (p:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN (B:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)) [2] by MESON_TAC [SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfiable]),2;
|miz}));;

let FINSAT_SATISFIABLE = Miz3_inline.prove
 (`psatisfiable B ==> finsat B`,
  ("@binding:Logic/fol_prop.ml:55:4:FINSAT_SATISFIABLE:0", {miz|parameter B be form->bool;
(psatisfiable:(form->bool)->bool) (B:form->bool)
==> (finsat:(form->bool)->bool) (B:form->bool) [1]
proof
  (psatisfiable:(form->bool)->bool) (B:form->bool)
  ==> (!(B':form->bool).
           (B':form->bool) SUBSET (B:form->bool) /\
           (FINITE:(form->bool)->bool) (B':form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [2]
    by MESON_TAC [SATISFIABLE_MONO; SUBSET_TRANS; FINITE_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let FINSAT_MAX = Miz3_inline.prove
 (`!A. finsat(A) ==> ?B. A SUBSET B /\ finsat(B) /\
                         !C. B SUBSET C /\ finsat(C) ==> (C = B)`,
  ("@binding:Logic/fol_prop.ml:60:4:FINSAT_MAX:0", {miz|!A.
    finsat A
    ==> (?B.
             A SUBSET B /\
             finsat B /\
             (!C. B SUBSET C /\ finsat C ==> C = B)) [1]
proof
  let A be form->bool;
  assume finsat A [2];
  (!x.
       (?y.
            A SUBSET x /\ x SUBSET y /\ finsat y \/
            A SUBSET y /\ y SUBSET x /\ finsat x)
       ==> A SUBSET x /\ x SUBSET x /\ finsat x) /\
  (!x y z.
       (A SUBSET x /\ x SUBSET y /\ finsat y) /\
       A SUBSET y /\
       y SUBSET z /\
       finsat z
       ==> A SUBSET x /\ x SUBSET z /\ finsat z) /\
  (!x y.
       (A SUBSET x /\ x SUBSET y /\ finsat y) /\
       A SUBSET y /\
       y SUBSET x /\
       finsat x
       ==> x = y) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [SUBSET_TRANS; SUBSET_REFL; FINSAT_MONO; SUBSET_ANTISYM]),2;
  poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poset; fld; IN_ELIM_THM]),2,3;
  poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C)
  ==> (poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) /\
       (!P.
            chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
            ==> (?y.
                     fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
                     (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)))
       ==> (?y.
                fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
                (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x)))
  ==> (?B.
           A SUBSET B /\
           finsat B /\
           (!C. B SUBSET C /\ finsat C ==> C = B)) [5]
  proof
    assume poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) [6];
    !x.
    (?y.
    A SUBSET x /\ x SUBSET y /\ finsat y \/
    A SUBSET y /\ y SUBSET x /\ finsat x) =
    (A SUBSET x /\ finsat x) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [SUBSET_TRANS; FINSAT_MONO; SUBSET_REFL]),2,6;
    fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) =
    (\B. A SUBSET B /\ finsat B) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; fld; IN_ELIM_THM]),2,6,7;
    fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) =
    (\B. A SUBSET B /\ finsat B)
    ==> ((!P.
    chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
    ==> (?y.
             fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
             (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)))
    ==> (?y.
        fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
        (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x)))
    ==> (?B. A SUBSET B /\ finsat B /\ (!C. B SUBSET C /\ finsat C ==> C = B)) [9]
    proof
      assume fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) =
             (\B. A SUBSET B /\ finsat B) [10];
      !C.
          chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) C
          ==> (?y.
                   (A SUBSET y /\ finsat y) /\
                   (!x. C x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [11]
      proof
        let C be (form->bool)->bool;
        (!x y.
             C x /\ C y
             ==> A SUBSET x /\ x SUBSET y /\ finsat y \/
                 A SUBSET y /\ y SUBSET x /\ finsat x)
        ==> (?y.
                 (A SUBSET y /\ finsat y) /\
                 (!x. C x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [12]
        proof
          assume !x y.
                     C x /\ C y
                     ==> A SUBSET x /\ x SUBSET y /\ finsat y \/
                         A SUBSET y /\ y SUBSET x /\ finsat x [13];
          C = {}
          ==> (?y.
                   (A SUBSET y /\ finsat y) /\
                   (!x. C x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [14]
          proof
            assume C = {} [15];
            (A SUBSET A /\ finsat A) /\
            (!x. C x ==> A SUBSET x /\ x SUBSET A /\ finsat A) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EMPTY; SUBSET_REFL]),2,6,10,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:form->bool")),2,6,10,13,15,16;
          ~(C = {})
          ==> (?y.
                   (A SUBSET y /\ finsat y) /\
                   (!x. C x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [17]
          proof
            assume ~(C = {}) [18];
            !u.
                u IN C
                ==> (A SUBSET UNIONS C /\ finsat (UNIONS C)) /\
                    (!x.
                         C x
                         ==> A SUBSET x /\
                             x SUBSET UNIONS C /\
                             finsat (UNIONS C)) [19]
            proof
              let u be form->bool;
              C u
              ==> (A SUBSET UNIONS C /\ finsat (UNIONS C)) /\
                  (!x.
                       C x
                       ==> A SUBSET x /\
                           x SUBSET UNIONS C /\
                           finsat (UNIONS C)) [20]
              proof
                assume C u [21];
                !x. x IN A ==> (?u. u IN C /\ x IN u) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN]),2,6,10,13,18,21;
                A SUBSET UNIONS C [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS; SUBSET; IN_ELIM_THM]),2,6,10,13,18,21,22;
                A SUBSET UNIONS C
                ==> (A SUBSET UNIONS C /\ finsat (UNIONS C)) /\
                    (!x.
                         C x
                         ==> A SUBSET x /\
                             x SUBSET UNIONS C /\
                             finsat (UNIONS C)) [24]
                proof
                  assume A SUBSET UNIONS C [25];
                  ?U. U IN C [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),2,6,10,13,18,21,25;
                  {} SUBSET UNIONS C ==> (?U. U IN C /\ {} SUBSET U) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EMPTY_SUBSET]),2,6,10,13,18,21,25,26;
                  !p s.
                      (s SUBSET UNIONS C
                       ==> (?U. U IN C /\ s SUBSET U))
                      ==> p INSERT s SUBSET UNIONS C
                      ==> (?U. U IN C /\ p INSERT s SUBSET U) [28]
                  proof
                    let p be form;
                    !W.
                        (W SUBSET UNIONS C
                         ==> (?U. U IN C /\ W SUBSET U))
                        ==> p INSERT W SUBSET UNIONS C
                        ==> (?U. U IN C /\ p INSERT W SUBSET U) [29]
                    proof
                      let W be form->bool;
                      p INSERT W SUBSET UNIONS C
                      ==> (W SUBSET UNIONS C
                           ==> (?U. U IN C /\ W SUBSET U))
                      ==> p INSERT W SUBSET UNIONS C
                      ==> (?U. U IN C /\ p INSERT W SUBSET U) [30]
                      proof
                        assume p INSERT W SUBSET UNIONS C [31];
                        W SUBSET UNIONS C [32]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN_INSERT; IN]),2,6,10,13,18,21,25,31;
                        W SUBSET UNIONS C
                        ==> (W SUBSET UNIONS C
                             ==> (?U. U IN C /\ W SUBSET U))
                        ==> (?U. U IN C /\ p INSERT W SUBSET U) [33]
                        proof
                          assume W SUBSET UNIONS C [34];
                          !v1.
                              (!x. W x ==> v1 x)
                              ==> C v1
                              ==> (?U.
                                       C U /\
                                       (!x. W x \/ x = p ==> U x)) [35]
                          proof
                            let v1 be form->bool;
                            assume !x. W x ==> v1 x [36];
                            assume C v1 [37];
                            !v2.
                                v2 p
                                ==> C v2
                                ==> (?U.
                                         C U /\
                                         (!x. W x \/ x = p ==> U x)) [38]
                            proof
                              let v2 be form->bool;
                              assume v2 p [39];
                              assume C v2 [40];
                              finsat v2
                              ==> v1 SUBSET v2
                              ==> A SUBSET v1
                              ==> (?U.
                                       C U /\
                                       (!x. W x \/ x = p ==> U x)) [41]
                              proof
                                assume finsat v2 [42];
                                assume v1 SUBSET v2 [43];
                                assume A SUBSET v1 [44];
                                finsat v2
                                ==> (!x. v1 x ==> v2 x)
                                ==> (!x. A x ==> v1 x)
                                ==> v2 p
                                ==> C v2
                                ==> (!x. W x ==> v1 x)
                                ==> C v1
                                ==> (!x. W x ==> UNIONS C x)
                                ==> (!x. A x ==> UNIONS C x)
                                ==> C u
                                ==> ~(C = {})
                                ==> fld
                                    (\B C.
                                         (!x. A x ==> B x) /\
                                         (!x. B x ==> C x) /\
                                         finsat C) =
                                    (\B. (!x. A x ==> B x) /\ finsat B)
                                ==> poset
                                    (\B C.
                                         (!x. A x ==> B x) /\
                                         (!x. B x ==> C x) /\
                                         finsat C)
                                ==> (!x. W x \/ x = p ==> v2 x) [45]
                                proof
                                  assume finsat v2 [46];
                                  assume !x. v1 x ==> v2 x [47];
                                  assume !x. A x ==> v1 x [48];
                                  assume v2 p [49];
                                  assume C v2 [50];
                                  assume !x. W x ==> v1 x [51];
                                  assume C v1 [52];
                                  assume !x. W x ==> UNIONS C x [53];
                                  assume !x. A x ==> UNIONS C x [54];
                                  assume C u [55];
                                  assume ~(C = {}) [56];
                                  assume fld
                                         (\B C.
                                              (!x. A x ==> B x) /\
                                              (!x. B x ==> C x) /\
                                              finsat C) =
                                         (\B.
                                              (!x. A x ==> B x) /\
                                              finsat B) [57];
                                  assume poset
                                         (\B C.
                                              (!x. A x ==> B x) /\
                                              (!x. B x ==> C x) /\
                                              finsat C) [58];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,58,57,56,55,54,53,52,51,50,49,48,47,46;
                                !x. W x \/ x = p ==> v2 x [59]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN])),2,6,10,18,21,25,34,37,36,40,39,44,43,42,45;
                                C v2 /\ (!x. W x \/ x = p ==> v2 x) [60]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,44,43,42,59;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v2:form->bool")),2,6,10,18,21,25,34,37,36,40,39,44,43,42,60;
                              finsat v1
                              ==> v2 SUBSET v1
                              ==> A SUBSET v2
                              ==> (?U.
                                       C U /\
                                       (!x. W x \/ x = p ==> U x)) [61]
                              proof
                                assume finsat v1 [62];
                                assume v2 SUBSET v1 [63];
                                assume A SUBSET v2 [64];
                                finsat v1
                                ==> (!x. v2 x ==> v1 x)
                                ==> (!x. A x ==> v2 x)
                                ==> v2 p
                                ==> C v2
                                ==> (!x. W x ==> v1 x)
                                ==> C v1
                                ==> (!x. W x ==> UNIONS C x)
                                ==> (!x. A x ==> UNIONS C x)
                                ==> C u
                                ==> ~(C = {})
                                ==> fld
                                    (\B C.
                                         (!x. A x ==> B x) /\
                                         (!x. B x ==> C x) /\
                                         finsat C) =
                                    (\B. (!x. A x ==> B x) /\ finsat B)
                                ==> poset
                                    (\B C.
                                         (!x. A x ==> B x) /\
                                         (!x. B x ==> C x) /\
                                         finsat C)
                                ==> (!x. W x \/ x = p ==> v1 x) [65]
                                proof
                                  assume finsat v1 [66];
                                  assume !x. v2 x ==> v1 x [67];
                                  assume !x. A x ==> v2 x [68];
                                  assume v2 p [69];
                                  assume C v2 [70];
                                  assume !x. W x ==> v1 x [71];
                                  assume C v1 [72];
                                  assume !x. W x ==> UNIONS C x [73];
                                  assume !x. A x ==> UNIONS C x [74];
                                  assume C u [75];
                                  assume ~(C = {}) [76];
                                  assume fld
                                         (\B C.
                                              (!x. A x ==> B x) /\
                                              (!x. B x ==> C x) /\
                                              finsat C) =
                                         (\B.
                                              (!x. A x ==> B x) /\
                                              finsat B) [77];
                                  assume poset
                                         (\B C.
                                              (!x. A x ==> B x) /\
                                              (!x. B x ==> C x) /\
                                              finsat C) [78];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,78,77,76,75,74,73,72,71,70,69,68,67,66;
                                !x. W x \/ x = p ==> v1 x [79]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN])),2,6,10,18,21,25,34,37,36,40,39,64,63,62,65;
                                C v1 /\ (!x. W x \/ x = p ==> v1 x) [80]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,64,63,62,79;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v1:form->bool")),2,6,10,18,21,25,34,37,36,40,39,64,63,62,80;
                              A SUBSET v1 /\ v1 SUBSET v2 /\ finsat v2 \/
                              A SUBSET v2 /\ v2 SUBSET v1 /\ finsat v1
                              ==> (?U.
                                       C U /\
                                       (!x. W x \/ x = p ==> U x)) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),2,6,10,18,21,25,34,37,36,40,39,41,61;
                              (C v1 /\ C v2
                               ==> A SUBSET v1 /\
                                   v1 SUBSET v2 /\
                                   finsat v2 \/
                                   A SUBSET v2 /\
                                   v2 SUBSET v1 /\
                                   finsat v1)
                              ==> (?U.
                                       C U /\
                                       (!x. W x \/ x = p ==> U x)) [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,81;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "v1:form->bool"; parse_term "v2:form->bool"]))),2,6,10,13,18,21,25,34,37,36,40,39,82;
                            (?u. C u /\ u p)
                            ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v2:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,34,37,36,38;
                            (?u. u IN C /\ p IN u)
                            ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,13,18,21,25,34,37,36,83;
                            (p = p \/ p IN W
                             ==> (?u. u IN C /\ p IN u))
                            ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,6,10,13,18,21,25,34,37,36,84;
                            (!x.
                                 x = p \/ x IN W
                                 ==> (?u. u IN C /\ x IN u))
                            ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:form")))),2,6,10,13,18,21,25,34,37,36,85;
                            p INSERT W SUBSET UNIONS C
                            ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; SUBSET; UNIONS; IN_ELIM_THM]),2,6,10,13,18,21,25,34,37,36,86;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form INSERT W SUBSET UNIONS C")),2,6,10,13,18,21,25,31,34,37,36,87;
                          (?U. C U /\ (!x. W x ==> U x))
                          ==> (?U. C U /\ (!x. W x \/ x = p ==> U x)) [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v1:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,31,34,35;
                          (?U. U IN C /\ W SUBSET U)
                          ==> (?U. U IN C /\ p INSERT W SUBSET U) [89]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; SUBSET; INSERT; IN_ELIM_THM]),2,6,10,13,18,21,25,31,34,88;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,31,34,89;
                        (W SUBSET UNIONS C
                         ==> (?U. U IN C /\ W SUBSET U))
                        ==> (?U. U IN C /\ p INSERT W SUBSET U) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "W:form->bool SUBSET (UNIONS C)") ASSUME_TAC),2,6,10,13,18,21,25,31,32,33;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,31,90;
                      ~(p INSERT W SUBSET UNIONS C)
                      ==> (W SUBSET UNIONS C
                           ==> (?U. U IN C /\ W SUBSET U))
                      ==> p INSERT W SUBSET UNIONS C
                      ==> (?U. U IN C /\ p INSERT W SUBSET U) [91]
                      proof
                        assume ~(p INSERT W SUBSET UNIONS C) [92];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,92;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:form INSERT W) SUBSET (UNIONS C)")),2,6,10,13,18,21,25,30,91;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "W:form->bool")),2,6,10,13,18,21,25,29;
                  !x s.
                      (s SUBSET UNIONS C
                       ==> (?U. U IN C /\ s SUBSET U))
                      ==> x INSERT s SUBSET UNIONS C
                      ==> (?U. U IN C /\ x INSERT s SUBSET U) [93]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:form")),2,6,10,13,18,21,25,28;
                  ({} SUBSET UNIONS C ==> (?U. U IN C /\ {} SUBSET U)) /\
                  (!x s.
                       (s SUBSET UNIONS C
                        ==> (?U. U IN C /\ s SUBSET U))
                       ==> x INSERT s SUBSET UNIONS C
                       ==> (?U. U IN C /\ x INSERT s SUBSET U)) [94]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,10,13,18,21,25,27,93;
                  !B.
                      FINITE B
                      ==> B SUBSET UNIONS C
                      ==> (?U. U IN C /\ B SUBSET U) [95]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT),2,6,10,13,18,21,25,94;
                  (!B.
                       FINITE B
                       ==> B SUBSET UNIONS C
                       ==> (?U. U IN C /\ B SUBSET U))
                  ==> finsat (UNIONS C) /\
                      (!x.
                           C x
                           ==> A SUBSET x /\
                               x SUBSET UNIONS C /\
                               finsat (UNIONS C)) [96]
                  proof
                    assume !B.
                               FINITE B
                               ==> B SUBSET UNIONS C
                               ==> (?U. U IN C /\ B SUBSET U) [97];
                    !B.
                        B SUBSET UNIONS C /\ FINITE B
                        ==> psatisfiable B [98]
                    proof
                      let B be form->bool;
                      FINITE B ==> B SUBSET UNIONS C ==> psatisfiable B [99]
                      proof
                        assume FINITE B [100];
                        assume B SUBSET UNIONS C [101];
                        !v. B SUBSET v ==> v IN C ==> psatisfiable B [102]
                        proof
                          let v be form->bool;
                          assume B SUBSET v [103];
                          assume v IN C [104];
                          B SUBSET v
                          ==> C v
                          ==> (C v /\ C v
                               ==> A SUBSET v /\ v SUBSET v /\ finsat v \/
                                   A SUBSET v /\ v SUBSET v /\ finsat v)
                          ==> psatisfiable B [105]
                          proof
                            assume B SUBSET v [106];
                            assume C v [107];
                            A SUBSET v /\ v SUBSET v /\ finsat v
                            ==> psatisfiable B [108]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [finsat]),2,6,10,18,21,25,101,100,107,106;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,101,100,107,106,108;
                          (C v /\ C v
                           ==> A SUBSET v /\ v SUBSET v /\ finsat v \/
                               A SUBSET v /\ v SUBSET v /\ finsat v)
                          ==> psatisfiable B [109]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),2,6,10,18,21,25,101,100,104,103,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "v:form->bool"; parse_term "v:form->bool"]))),2,6,10,13,18,21,25,101,100,104,103,109;
                        (?U. U IN C /\ B SUBSET U) ==> psatisfiable B [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,101,100,102;
                        (FINITE B
                         ==> B SUBSET UNIONS C
                         ==> (?U. U IN C /\ B SUBSET U))
                        ==> psatisfiable B [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,101,100,110;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "B:form->bool")))),2,6,10,13,18,21,25,97,101,100,111;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,6,10,13,18,21,25,97,99;
                    finsat (UNIONS C) [112]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [finsat]),2,6,10,13,18,21,25,97,98;
                    finsat (UNIONS C)
                    ==> finsat (UNIONS C) /\
                        (!x.
                             C x
                             ==> A SUBSET x /\
                                 x SUBSET UNIONS C /\
                                 finsat (UNIONS C)) [113]
                    proof
                      assume finsat (UNIONS C) [114];
                      !v. C v ==> A SUBSET v /\ v SUBSET UNIONS C [115]
                      proof
                        let v be form->bool;
                        C v ==> A SUBSET v /\ v SUBSET UNIONS C [116]
                        proof
                          assume C v [117];
                          A SUBSET v [118]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,10,13,18,21,25,97,114,117;
                          !x. v x ==> (?u. C u /\ u x) [119]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,10,13,18,21,25,97,114,117;
                          v SUBSET UNIONS C [120]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; UNIONS; IN_ELIM_THM; IN]),2,6,10,13,18,21,25,97,114,117,119;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,10,13,18,21,25,97,114,117,118,120;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,6,10,13,18,21,25,97,114,116;
                      !x. C x ==> A SUBSET x /\ x SUBSET UNIONS C [121]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:form->bool")),2,6,10,13,18,21,25,97,114,115;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,97,114,121;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "finsat (UNIONS C :form->bool)") ASSUME_TAC),2,6,10,13,18,21,25,97,112,113;
                  finsat (UNIONS C) /\
                  (!x.
                       C x
                       ==> A SUBSET x /\
                           x SUBSET UNIONS C /\
                           finsat (UNIONS C)) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!B:form->bool. FINITE B ==> B SUBSET (UNIONS C)\n                               ==> ?U. U IN C /\\ B SUBSET U")
  ASSUME_TAC),2,6,10,13,18,21,25,95,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,122;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "A:form->bool SUBSET (UNIONS C)") ASSUME_TAC),2,6,10,13,18,21,23,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,13,18,20;
            (A SUBSET UNIONS C /\ finsat (UNIONS C)) /\
            (!x.
                 C x
                 ==> A SUBSET x /\
                     x SUBSET UNIONS C /\
                     finsat (UNIONS C)) [123] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "u:form->bool") MP_TAC)
     (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY]))),2,6,10,13,18,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIONS (C:(form->bool)->bool)")),2,6,10,13,18,123;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "C:(form->bool)->bool = EMPTY")),2,6,10,13,14,17;
        (!x y.
             x IN C /\ y IN C
             ==> A SUBSET x /\ x SUBSET y /\ finsat y \/
                 A SUBSET y /\ y SUBSET x /\ finsat x)
        ==> (?y.
                 (A SUBSET y /\ finsat y) /\
                 (!x. C x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [124]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [chain]),2,6,10,124;
      !P.
          chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
          ==> (?y.
                   (A SUBSET y /\ finsat y) /\
                   (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)) [125]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "C:(form->bool)->bool")),2,6,10,11;
      (?y.
           (A SUBSET y /\ finsat y) /\
           (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x))
      ==> (?B.
               A SUBSET B /\
               finsat B /\
               (!C. B SUBSET C /\ finsat C ==> C = B)) [126]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [SUBSET_TRANS]),2,6,10;
      ((!P.
            chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
            ==> (?y.
                     (A SUBSET y /\ finsat y) /\
                     (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)))
       ==> (?y.
                (A SUBSET y /\ finsat y) /\
                (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x)))
      ==> (?B.
               A SUBSET B /\
               finsat B /\
               (!C. B SUBSET C /\ finsat C ==> C = B)) [127] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),2,6,10,125,126;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,127;
    ((!P.
    chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
    ==> (?y.
         fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
         (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)))
    ==> (?y.
    fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
    (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x)))
    ==> (?B. A SUBSET B /\ finsat B /\ (!C. B SUBSET C /\ finsat C ==> C = B)) [128] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "fld(\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C)) =\n                 \\B. A SUBSET B /\\ finsat(B)")
  ASSUME_TAC),2,6,8,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,6,128;
  (poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) /\
   (!P.
        chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
        ==> (?y.
                 fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
                 (!x. P x ==> A SUBSET x /\ x SUBSET y /\ finsat y)))
   ==> (?y.
            fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
            (!x. A SUBSET y /\ y SUBSET x /\ finsat x ==> y = x)))
  ==> (?B.
           A SUBSET B /\
           finsat B /\
           (!C. B SUBSET C /\ finsat C ==> C = B)) [129] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "poset (\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C))")
  ASSUME_TAC),2,4,5;
  (poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) /\
   (!P.
        chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
        ==> (?y.
                 fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
                 (!x.
                      P x
                      ==> (\C. A SUBSET x /\ x SUBSET C /\ finsat C) y)))
   ==> (?y.
            fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
            (!x.
                 (\C. A SUBSET y /\ y SUBSET C /\ finsat C) x ==> y = x)))
  ==> (?B.
           A SUBSET B /\
           finsat B /\
           (!C. B SUBSET C /\ finsat C ==> C = B)) [130]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),2,129;
  (poset (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) /\
   (!P.
        chain (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) P
        ==> (?y.
                 fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
                 (!x.
                      P x
                      ==> (\B C. A SUBSET B /\ B SUBSET C /\ finsat C)
                          x
                          y)))
   ==> (?y.
            fld (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y /\
            (!x.
                 (\B C. A SUBSET B /\ B SUBSET C /\ finsat C) y x
                 ==> y = x)))
  ==> (?B.
           A SUBSET B /\
           finsat B /\
           (!C. B SUBSET C /\ finsat C ==> C = B)) [131]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (PBETA_TAC)),2,130;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C)") ZL)),2,131;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Compactness.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINSAT_EXTEND = Miz3_inline.prove
 (`finsat(B) ==> finsat(p INSERT B) \/ finsat(Not p INSERT B)`,
  ("@binding:Logic/fol_prop.ml:134:4:FINSAT_EXTEND:0", {miz|parameter p be form;
parameter B be form->bool;
finsat B ==> finsat (p INSERT B) \/ finsat (Not p INSERT B) [1]
proof
  (!B'. B' SUBSET B /\ FINITE B' ==> psatisfiable B')
  ==> (!B'. B' SUBSET p INSERT B /\ FINITE B' ==> psatisfiable B') \/
      (!B'. B' SUBSET Not p INSERT B /\ FINITE B' ==> psatisfiable B') [2]
  proof
    assume !B'. B' SUBSET B /\ FINITE B' ==> psatisfiable B' [3];
    !D C.
    ~psatisfiable D
    ==> FINITE D
    ==> D SUBSET Not p INSERT B
    ==> ~psatisfiable C
    ==> FINITE C
    ==> C SUBSET p INSERT B
    ==> F [4]
    proof
      let D C be form->bool;
      assume ~psatisfiable D [5];
      assume FINITE D [6];
      assume D SUBSET Not p INSERT B [7];
      assume ~psatisfiable C [8];
      assume FINITE C [9];
      assume C SUBSET p INSERT B [10];
      C DELETE p UNION D DELETE Not p SUBSET B [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASSUM_LIST SET_TAC),10,9,8,7,6,5;
      (!v. ?p. p IN C /\ ~pholds v p)
      ==> (!v. ?p. p IN D /\ ~pholds v p)
      ==> (!v.
               ?p'.
                   (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                   ~pholds v p') [12]
      proof
        assume !v. ?p. p IN C /\ ~pholds v p [13];
        assume !v. ?p. p IN D /\ ~pholds v p [14];
        !v.
            ?p'.
                (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                ~pholds v p' [15]
        proof
          let v be form->bool;
          !q.
              ~pholds v q
              ==> q IN C
              ==> (?p'.
                       (p' IN C /\ ~(p' = p) \/
                        p' IN D /\ ~(p' = Not p)) /\
                       ~pholds v p') [16]
          proof
            let q be form;
            assume ~pholds v q [17];
            assume q IN C [18];
            p = q
            ==> (?p'.
                     (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                     ~pholds v p') [19]
            proof
              assume p = q [20];
              !r.
                  ~pholds v r
                  ==> r IN D
                  ==> (?p'.
                           (p' IN C /\ ~(p' = p) \/
                            p' IN D /\ ~(p' = Not p)) /\
                           ~pholds v p') [21]
              proof
                let r be form;
                assume ~pholds v r [22];
                assume r IN D [23];
                ~pholds v (Not q) ==> Not q IN D ==> F [24]
                proof
                  assume ~pholds v (Not q) [25];
                  assume Not q IN D [26];
                  ~pholds v (Not q) ==> F [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [PHOLDS]),10,9,7,6,18,17,20,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~pholds v (Not q)")),10,9,7,6,18,17,20,26,25,27;
                ~(r = Not q) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),10,9,7,6,18,17,20,23,22,24;
                r IN C /\ ~(r = q) \/ ~(r = Not q) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),10,9,7,6,18,17,20,23,22,28;
                (r IN C /\ ~(r = p) \/ r IN D /\ ~(r = Not p)) /\
                ~pholds v r [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,7,6,18,17,20,23,22,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r:form")),10,9,7,6,18,17,20,23,22,30;
              (?p. p IN D /\ ~pholds v p)
              ==> (?p'.
                       (p' IN C /\ ~(p' = p) \/
                        p' IN D /\ ~(p' = Not p)) /\
                       ~pholds v p') [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") STRIP_ASSUME_TAC)),10,9,7,6,18,17,20,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "v:form->bool")))),10,9,7,6,14,18,17,20,31;
            ~(p = q)
            ==> (?p'.
                     (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                     ~pholds v p') [32]
            proof
              assume ~(p = q) [33];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,9,7,6,14,18,17,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form = q")),10,9,7,6,14,18,17,19,32;
          (?p. p IN C /\ ~pholds v p)
          ==> (?p'.
                   (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                   ~pholds v p') [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),10,9,7,6,14,16;
          (!v. ?p. p IN C /\ ~pholds v p)
          ==> (?p'.
                   (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                   ~pholds v p') [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:form->bool")))),10,9,7,6,14,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!v. ?p. p IN C /\\ ~pholds v p")),10,9,7,6,14,13,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:form->bool")),10,9,7,6,14,13,15;
      (!v. ?p. p IN D /\ ~pholds v p)
      ==> (!v. ?p. p IN C /\ ~pholds v p)
      ==> (!v.
               ?p'.
                   (p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)) /\
                   ~pholds v p') [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT DISCH_TAC),10,9,7,6,12;
      ~(?v. !p. p IN D ==> pholds v p)
      ==> ~(?v. !p. p IN C ==> pholds v p)
      ==> ~(?v.
                !p'.
                    p' IN C /\ ~(p' = p) \/ p' IN D /\ ~(p' = Not p)
                    ==> pholds v p') [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP]),10,9,7,6,36;
      ~psatisfiable D
      ==> ~psatisfiable C
      ==> ~psatisfiable (C DELETE p UNION D DELETE Not p) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable; IN_DELETE; IN_UNION]),10,9,7,6,37;
      ~psatisfiable C
      ==> ~psatisfiable (C DELETE p UNION D DELETE Not p) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(psatisfiable D)")),10,9,7,6,5,38;
      ~psatisfiable (C DELETE p UNION D DELETE Not p) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(psatisfiable C)")),10,9,8,7,6,5,39;
      C DELETE p UNION D DELETE Not p SUBSET B /\
      ~psatisfiable (C DELETE p UNION D DELETE Not p) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,11,40;
      (C DELETE p UNION D DELETE Not p SUBSET B /\
       FINITE (C DELETE p UNION D DELETE Not p)
       ==> psatisfiable (C DELETE p UNION D DELETE Not p))
      ==> F [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; FINITE_UNION; FINITE_DELETE]),10,9,8,7,6,5,41;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "(C DELETE p) UNION (D DELETE Not p)")))),3,10,9,8,7,6,5,42;
    (?B'. (B' SUBSET p INSERT B /\ FINITE B') /\ ~psatisfiable B') /\
    (?B'. (B' SUBSET Not p INSERT B /\ FINITE B') /\ ~psatisfiable B')
    ==> F [43] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "C:form->bool") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "D:form->bool") STRIP_ASSUME_TAC))),3,4;
    ~ ~((!B'. B' SUBSET p INSERT B /\ FINITE B' ==> psatisfiable B') \/
    (!B'. B' SUBSET Not p INSERT B /\ FINITE B' ==> psatisfiable B')) [44]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) MP_TAC (REWRITE_RULE [DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP]))),3,43;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),3,44;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let FINSAT_MAX_COMPLETE = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. p IN B \/ Not(p) IN B`,
  ("@binding:Logic/fol_prop.ml:159:4:FINSAT_MAX_COMPLETE:0", {miz|parameter B be form->bool;
finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
==> (forall p. p IN B \/ Not p IN B)
proof
  assume finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B) [hyp];
  finsat B [part] by MESON_TAC, hyp;
  forall C. B SUBSET C /\ finsat C ==> C = B [part2] by MESON_TAC, hyp;
  let p be form;
  now [first]
    assume finsat (p INSERT B) [hyp2];
    thus p IN B \/ Not p IN B
    proof
      B SUBSET p INSERT B /\ finsat (p INSERT B) [sufficient3] by (ASM_REWRITE_TAC [] THEN SET_TAC []), part, part2, hyp2;
      p INSERT B = B [sufficient2] by FIRST_ASSUM MATCH_MP_TAC, part, part2, hyp2, sufficient3;
      p IN B [sufficient] by REWRITE_TAC [ABSORPTION], sufficient2;
    qed by DISJ1_TAC, part, part2, hyp2, sufficient;
  end;
  now [second]
    assume finsat (Not p INSERT B) [hyp3];
    thus p IN B \/ Not p IN B
    proof
      B SUBSET Not p INSERT B /\ finsat (Not p INSERT B) [sufficient6] by (ASM_REWRITE_TAC [] THEN SET_TAC []), part, part2, hyp3;
      Not p INSERT B = B [sufficient5] by FIRST_ASSUM MATCH_MP_TAC, part, part2, hyp3, sufficient6;
      Not p IN B [sufficient4] by REWRITE_TAC [ABSORPTION], sufficient5;
    qed by DISJ2_TAC, part, part2, hyp3, sufficient4;
  end;
qed by FIRST_ASSUM ((o) DISJ_CASES_TAC (MATCH_MP FINSAT_EXTEND)), part, part2, first, second;
|miz}));;

let FINSAT_MAX_COMPLETE_STRONG = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. Not(p) IN B <=> ~(p IN B)`,
  ("@binding:Logic/fol_prop.ml:168:4:FINSAT_MAX_COMPLETE_STRONG:0", {miz|parameter B be form->bool;
finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
==> (forall p. Not p IN B <=> ~(p IN B))
proof
  assume finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B) [hyp];
  let p be form;
  (p IN B \/ Not p IN B) /\ ~(p IN B /\ Not p IN B) [sufficient]
  proof
    thus p IN B \/ Not p IN B by ASM_MESON_TAC [FINSAT_MAX_COMPLETE], hyp;
    thus ~(p IN B /\ Not p IN B)
    proof
      now [sufficient2]
        assume p IN B /\ Not p IN B [hyp2];
        thus false
        proof
          (forall x. x = p \/ x = Not p ==> x IN B) /\
          ~(exists v. forall p'. p' = p \/ p' = Not p ==> pholds v p') [sufficient8]
          proof
            thus forall x. x = p \/ x = Not p ==> x IN B by ASM_MESON_TAC [], hyp, hyp2;
            thus ~(exists v. forall p'. p' = p \/ p' = Not p ==> pholds v p')
            proof
              now [sufficient9]
                let v be form->bool;
                thus (forall p'. p' = p \/ p' = Not p ==> pholds v p') ==> false
                proof
                  exists p'. p' = p /\ ~pholds v p' \/ p' = Not p /\ ~pholds v p' [sufficient11] by (REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2; PHOLDS] THEN CONV_TAC TAUT), hyp, hyp2;
                  exists p'. (p' = p \/ p' = Not p) /\ ~pholds v p' [sufficient10] by REWRITE_TAC [TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`], sufficient11;
                qed by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM], sufficient10;
              end;
            qed by DISCH_THEN (CHOOSE_THEN MP_TAC), hyp, hyp2, sufficient9;
          end;
          ~((forall x. x = p \/ x = Not p ==> x IN B)
            ==> (exists v. forall p'. p' = p \/ p' = Not p ==> pholds v p')) [sufficient7] by REWRITE_TAC [NOT_IMP], sufficient8;
          ~({p, Not p} SUBSET B ==> psatisfiable {p, Not p}) [sufficient6] by REWRITE_TAC [psatisfiable; IN_INSERT; SUBSET; NOT_IN_EMPTY], sufficient7;
          ({p, Not p} SUBSET B /\ FINITE {p, Not p} ==> psatisfiable {p, Not p})
          ==> false [sufficient5] by REWRITE_TAC [FINITE_INSERT; FINITE_RULES], sufficient6;
          ~(forall B'. B' SUBSET B /\ FINITE B' ==> psatisfiable B') [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `{ p, (Not p) }`)), hyp, hyp2, sufficient5;
          finsat B ==> false [sufficient3] by REWRITE_TAC [finsat], sufficient4;
        qed by MATCH_MP_TAC, sufficient3, hyp;
      end;
    qed by DISCH_TAC, hyp, sufficient2;
  end;
qed by MATCH_MP_TAC (TAUT `(a \/ b) /\ ~(a /\ b) ==> (b <=> ~a)`), sufficient;
|miz}));;

let FINSAT_DEDUCTION = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. p IN B <=> ?A. FINITE(A) /\ A SUBSET B /\
                        !v. (!q. q IN A ==> pholds v q) ==> pholds v p`,
  ("@binding:Logic/fol_prop.ml:187:4:FINSAT_DEDUCTION:0", {miz|parameter B be form->bool;
finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
==> (forall p.
         p IN B <=>
         (exists A.
              FINITE A /\
              A SUBSET B /\
              (forall v.
                   (forall q. q IN A ==> pholds v q) ==> pholds v p)))
proof
  assume finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B) [hyp];
  finsat B [part] by MESON_TAC, hyp;
  forall C. B SUBSET C /\ finsat C ==> C = B [part2] by MESON_TAC, hyp;
  let p be form;
  now [forward]
    assume p IN B [hyp2];
    thus exists A.
        FINITE A /\
        A SUBSET B /\
        (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p)
    proof
      take {p};
      {p} SUBSET B /\
      (forall v. (forall q. q IN {p} ==> pholds v q) ==> pholds v p) [sufficient] by (REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC []), part, part2, hyp2;
    qed by REWRITE_TAC [FINITE_INSERT; FINITE_RULES], sufficient;
  end;
  (exists A.
       FINITE A /\
       A SUBSET B /\
       (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p))
  ==> p IN B [backward]
  proof
    now [sufficient2]
      let A be form->bool;
      assume FINITE A [hyp3];
      assume A SUBSET B [hyp4];
      assume forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p [hyp5];
      thus p IN B
      proof
        B SUBSET p INSERT B /\ finsat (p INSERT B) [sufficient4]
        proof
          thus B SUBSET p INSERT B by SET_TAC [], part, part2, hyp3, hyp4, hyp5;
          thus finsat (p INSERT B)
          proof
            now [sufficient8]
              let A1 be form->bool;
              assume A1 SUBSET p INSERT B [hyp6];
              assume FINITE A1 [hyp7];
              assume ~psatisfiable A1 [hyp8];
              thus exists B'. (B' SUBSET B /\ FINITE B') /\ ~psatisfiable B'
              proof
                take A UNION A1 DELETE p;
                A UNION A1 DELETE p SUBSET B /\ ~psatisfiable (A UNION A1 DELETE p) [sufficient9]
                proof
                  thus A UNION A1 DELETE p SUBSET B by ASSUM_LIST SET_TAC, part2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                  thus ~psatisfiable (A UNION A1 DELETE p)
                  proof
                    ~psatisfiable A1
                    ==> (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p)
                    ==> ~psatisfiable (A UNION A1 DELETE p) [sufficient11] by (REWRITE_TAC [psatisfiable; IN_UNION; IN_DELETE] THEN MESON_TAC []), part2, hyp3, hyp4, hyp6, hyp7;
                    (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p)
                    ==> ~psatisfiable (A UNION A1 DELETE p) [sufficient10] by MATCH_MP_TAC, sufficient11, hyp8;
                  qed by MATCH_MP_TAC, sufficient10, hyp5;
                end;
              qed by ASM_REWRITE_TAC [FINITE_UNION; FINITE_DELETE], part2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient9;
            end;
            (exists B'. (B' SUBSET p INSERT B /\ FINITE B') /\ ~psatisfiable B')
            ==> (exists B'. (B' SUBSET B /\ FINITE B') /\ ~psatisfiable B') [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `A1:form->bool` STRIP_ASSUME_TAC), part2, hyp3, hyp4, hyp5, sufficient8;
            ~finsat (p INSERT B) ==> ~finsat B [sufficient6] by REWRITE_TAC [finsat; NOT_FORALL_THM; NOT_IMP], sufficient7;
            finsat B ==> finsat (p INSERT B) [sufficient5] by CONV_TAC CONTRAPOS_CONV, part2, hyp3, hyp4, hyp5, sufficient6;
          qed by MATCH_MP_TAC, sufficient5, part;
        end;
        p INSERT B = B [sufficient3] by FIRST_ASSUM MATCH_MP_TAC, part, part2, hyp3, hyp4, hyp5, sufficient4;
      qed by REWRITE_TAC [ABSORPTION], sufficient3;
    end;
  qed by STRIP_TAC, part, part2, sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let FINSAT_MAX_CONSISTENT = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> ~(False IN B)`,
  ("@binding:Logic/fol_prop.ml:210:4:FINSAT_MAX_CONSISTENT:0", {miz|parameter B be form->bool;
finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
==> ~(False IN B)
proof
  False IN B ==> ~finsat B [sufficient3]
  proof
    assume False IN B [hyp];
    now [first]
      let x be form;
      assume x = False [hyp2];
      thus x IN B by ASM_REWRITE_TAC [], hyp, hyp2;
    end;
    now [second]
      let v be form->bool;
      thus exists p. p = False /\ ~pholds v p by MESON_TAC [PHOLDS], hyp;
    end;
    (forall x. x = False ==> x IN B) /\
    (forall v. exists p. p = False /\ ~pholds v p) [sufficient8] by REPEAT STRIP_TAC, hyp, first, second;
    ~((forall x. x = False ==> x IN B)
      ==> (exists v. forall p. p = False ==> pholds v p)) [sufficient7] by REWRITE_TAC [NOT_IMP; NOT_FORALL_THM; NOT_EXISTS_THM], sufficient8;
    ~({False} SUBSET B
      ==> (exists v. forall p. p IN {False} ==> pholds v p)) [sufficient6] by REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY], sufficient7;
    ({False} SUBSET B /\ FINITE {False} ==> psatisfiable {False}) ==> false [sufficient5] by ASM_REWRITE_TAC [FINITE_INSERT; FINITE_RULES; psatisfiable], hyp, sufficient6;
    ~(forall B'. B' SUBSET B /\ FINITE B' ==> psatisfiable B') [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `{False}`)), hyp, sufficient5;
  qed by REWRITE_TAC [finsat], sufficient4;
  ~ ~(False IN B) ==> ~finsat B [sufficient2] by REWRITE_TAC [], sufficient3;
  finsat B ==> ~(False IN B) [sufficient] by CONV_TAC CONTRAPOS_CONV, sufficient2;
qed by DISCH_THEN ((o) MP_TAC CONJUNCT1), sufficient;
|miz}));;

let FINSAT_MAX_HOMO = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p q. (p --> q) IN B <=> p IN B ==> q IN B`,
  ("@binding:Logic/fol_prop.ml:222:4:FINSAT_MAX_HOMO:0", {miz|parameter B be form->bool;
finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
==> (forall p q. p --> q IN B <=> p IN B ==> q IN B)
proof
  assume finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B) [hyp];
  let p q be form;
  p --> q IN B ==> p IN B ==> q IN B [forward]
  proof
    now [sufficient2]
      let A1 be form->bool;
      assume FINITE A1 [hyp2];
      assume A1 SUBSET B [hyp3];
      assume forall v. (forall q. q IN A1 ==> pholds v q) ==> pholds v (p --> q) [hyp4];
      thus (exists A.
           FINITE A /\
           A SUBSET B /\
           (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p))
      ==> (exists A.
               FINITE A /\
               A SUBSET B /\
               (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q))
      proof
        now [sufficient3]
          let A2 be form->bool;
          assume FINITE A2 [hyp5];
          assume A2 SUBSET B [hyp6];
          assume forall v. (forall q. q IN A2 ==> pholds v q) ==> pholds v p [hyp7];
          thus exists A.
              FINITE A /\
              A SUBSET B /\
              (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q)
          proof
            take A1 UNION A2;
            A1 UNION A2 SUBSET B /\
            (forall v. (forall q. q IN A1 UNION A2 ==> pholds v q) ==> pholds v q) [sufficient4]
            proof
              thus A1 UNION A2 SUBSET B by ASSUM_LIST SET_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
              thus forall v. (forall q. q IN A1 UNION A2 ==> pholds v q) ==> pholds v q
              proof
                (forall v. (forall q. q IN A1 ==> pholds v q) ==> pholds v (p --> q))
                ==> (forall v. (forall q. q IN A2 ==> pholds v q) ==> pholds v p)
                ==> (forall v.
                         (forall q. q IN A1 UNION A2 ==> pholds v q) ==> pholds v q) [sufficient6] by (REWRITE_TAC [entails; IN_UNION; PHOLDS] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp5, hyp6;
                (forall v. (forall q. q IN A2 ==> pholds v q) ==> pholds v p)
                ==> (forall v.
                         (forall q. q IN A1 UNION A2 ==> pholds v q) ==> pholds v q) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp4;
              qed by MATCH_MP_TAC, sufficient5, hyp7;
            end;
          qed by ASM_REWRITE_TAC [FINITE_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient4;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `A2:form->bool` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, hyp4, sufficient3;
    end;
    (exists A.
         FINITE A /\
         A SUBSET B /\
         (forall v.
              (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q)))
    ==> (exists A.
             FINITE A /\
             A SUBSET B /\
             (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v p))
    ==> (exists A.
             FINITE A /\
             A SUBSET B /\
             (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `A1:form->bool` STRIP_ASSUME_TAC), hyp, sufficient2;
  qed by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_DEDUCTION th]), hyp, sufficient;
  (p IN B ==> q IN B) ==> p --> q IN B [backward]
  proof
    now [first]
      let A be form->bool;
      assume FINITE A [hyp8];
      assume A SUBSET B [hyp9];
      assume forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (Not p) [hyp10];
      thus exists A.
          FINITE A /\
          A SUBSET B /\
          (forall v.
               (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q))
      proof
        (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (Not p))
        ==> (forall v.
                 (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q)) [sufficient12] by (REWRITE_TAC [PHOLDS] THEN MESON_TAC []), hyp, hyp8, hyp9;
        forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q) [sufficient11] by MATCH_MP_TAC, sufficient12, hyp10;
        FINITE A /\
        A SUBSET B /\
        (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q)) [sufficient10] by ASM_REWRITE_TAC [], hyp, hyp8, hyp9, hyp10, sufficient11;
      qed by EXISTS_TAC `A:form->bool`, hyp, hyp8, hyp9, hyp10, sufficient10;
    end;
    now [second]
      let A be form->bool;
      assume FINITE A [hyp11];
      assume A SUBSET B [hyp12];
      assume forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q [hyp13];
      thus exists A.
          FINITE A /\
          A SUBSET B /\
          (forall v.
               (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q))
      proof
        (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q)
        ==> (forall v.
                 (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q)) [sufficient15] by (REWRITE_TAC [PHOLDS] THEN MESON_TAC []), hyp, hyp11, hyp12;
        forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q) [sufficient14] by MATCH_MP_TAC, sufficient15, hyp13;
        FINITE A /\
        A SUBSET B /\
        (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q)) [sufficient13] by ASM_REWRITE_TAC [], hyp, hyp11, hyp12, hyp13, sufficient14;
      qed by EXISTS_TAC `A:form->bool`, hyp, hyp11, hyp12, hyp13, sufficient13;
    end;
    (exists A.
         FINITE A /\
         A SUBSET B /\
         (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v (Not p))) \/
    (exists A.
         FINITE A /\
         A SUBSET B /\
         (forall v. (forall q. q IN A ==> pholds v q) ==> pholds v q))
    ==> (exists A.
             FINITE A /\
             A SUBSET B /\
             (forall v.
                  (forall q. q IN A ==> pholds v q) ==> pholds v (p --> q))) [sufficient9] by STRIP_TAC, hyp, first, second;
    Not p IN B \/ q IN B ==> p --> q IN B [sufficient8] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_DEDUCTION th]), hyp, sufficient9;
    ~(p IN B) \/ q IN B ==> p --> q IN B [sufficient7] by FIRST_ASSUM
      (fun th -> REWRITE_TAC [GSYM (MATCH_MP FINSAT_MAX_COMPLETE_STRONG th)]), hyp, sufficient8;
  qed by GEN_REWRITE_TAC LAND_CONV [TAUT `p ==> q <=> ~p \/ q`], hyp, sufficient7;
qed by EQ_TAC, forward, backward;
|miz}));;

let COMPACT_PROP = Miz3_inline.prove
 (`(!B. FINITE(B) /\ B SUBSET A
        ==> ?d. !r. r IN B ==> pholds(d) r)
   ==> ?d. !r. r IN A ==> pholds(d) r`,
  ("@binding:Logic/fol_prop.ml:243:4:COMPACT_PROP:0", {miz|parameter A be form->bool;
(forall B.
     FINITE B /\ B SUBSET A
     ==> (exists d. forall r. r IN B ==> pholds d r))
==> (exists d. forall r. r IN A ==> pholds d r)
proof
  assume forall B.
      FINITE B /\ B SUBSET A
      ==> (exists d. forall r. r IN B ==> pholds d r) [hyp];
  finsat A [first] by (REWRITE_TAC [finsat; psatisfiable] THEN ASM_MESON_TAC []), hyp;
  (exists B.
       A SUBSET B /\
       finsat B /\
       (forall C. B SUBSET C /\ finsat C ==> C = B))
  ==> (exists d. forall r. r IN A ==> pholds d r) [second]
  proof
    now [sufficient]
      let B be form->bool;
      thus A SUBSET B /\ finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B)
      ==> (exists d. forall r. r IN A ==> pholds d r)
      proof
        now [sufficient2]
          assume A SUBSET B [hyp2];
          assume finsat B /\ (forall C. B SUBSET C /\ finsat C ==> C = B) [hyp3];
          thus exists d. forall r. r IN A ==> pholds d r
          proof
            take \p. p IN B;
            forall a0 a1.
                (pholds (\p. p IN B) a0 <=> a0 IN B) /\
                (pholds (\p. p IN B) a1 <=> a1 IN B)
                ==> (pholds (\p. p IN B) a0 ==> pholds (\p. p IN B) a1 <=>
                     a0 --> a1 IN B) [sufficient6] by (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_MAX_HOMO th]) THEN SIMP_TAC []), hyp, hyp2, hyp3;
            ~(False IN B) /\
            (forall a0 a1.
                 (pholds (\p. p IN B) a0 <=> a0 IN B) /\
                 (pholds (\p. p IN B) a1 <=> a1 IN B)
                 ==> (pholds (\p. p IN B) a0 ==> pholds (\p. p IN B) a1 <=>
                      a0 --> a1 IN B)) [sufficient5] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_MAX_CONSISTENT th]), hyp, hyp2, hyp3, sufficient6;
            (pholds (\p. p IN B) False <=> False IN B) /\
            (forall a0 a1. pholds (\p. p IN B) (Atom a0 a1) <=> Atom a0 a1 IN B) /\
            (forall a0 a1.
                 (pholds (\p. p IN B) a0 <=> a0 IN B) /\
                 (pholds (\p. p IN B) a1 <=> a1 IN B)
                 ==> (pholds (\p. p IN B) (a0 --> a1) <=> a0 --> a1 IN B)) /\
            (forall a0 a1.
                 (pholds (\p. p IN B) a1 <=> a1 IN B)
                 ==> (pholds (\p. p IN B) (!! a0 a1) <=> !! a0 a1 IN B)) [sufficient4] by REWRITE_TAC [pholds], sufficient5;
            forall r. pholds (\p. p IN B) r <=> r IN B [sufficient3] by MATCH_MP_TAC form_INDUCTION, sufficient4;
          qed by SUBGOAL_THEN `!r. pholds (\p. p IN B) r <=> r IN B`
            (fun th -> ASM_MESON_TAC [th; SUBSET]), hyp, hyp2, hyp3, sufficient3;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC), hyp, sufficient2;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `B:form->bool` MP_TAC), hyp, sufficient;
qed by SUBGOAL_THEN `finsat(A)` ((o) MP_TAC (MATCH_MP FINSAT_MAX)), hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Important variant used in proving Uniformity for FOL.                     *)
(* ------------------------------------------------------------------------- *)

let COMPACT_PROP_ALT = Miz3_inline.prove
 (`!A. (!d. ?p. p IN A /\ pholds d p)
       ==> ?B. FINITE(B) /\ B SUBSET A /\ (!d. ?p. p IN B /\ pholds d p)`,
  ("@binding:Logic/fol_prop.ml:264:4:COMPACT_PROP_ALT:0", {miz|!A. ((forall d. exists p. p IN A /\ pholds d p)
==> (exists B.
         FINITE B /\
         B SUBSET A /\
         (forall d. exists p. p IN B /\ pholds d p)))
proof
  let A be form->bool;
  assume forall d. exists p. p IN A /\ pholds d p [hyp];
  ~(exists d. forall r. r IN {Not q | q IN A} ==> pholds d r) [first]
  proof
    forall d. exists r. r IN {Not q | q IN A} /\ ~pholds d r [sufficient] by (REWRITE_TAC [IN_ELIM_THM; Not_DEF] THEN ASM_MESON_TAC [pholds]), hyp;
  qed by REWRITE_TAC [NOT_FORALL_THM; NOT_EXISTS_THM; NOT_IMP], sufficient;
  ~(exists d. forall r. r IN {Not q | q IN A} ==> pholds d r)
  ==> (exists B.
           FINITE B /\
           B SUBSET A /\
           (forall d. exists p. p IN B /\ pholds d p)) [second]
  proof
    now [sufficient4]
      let B be form->bool;
      assume FINITE B [hyp2];
      assume B SUBSET {Not q | q IN A} [hyp3];
      assume forall d. exists r. r IN B /\ ~pholds d r [hyp4];
      thus exists B.
          FINITE B /\
          B SUBSET A /\
          (forall d. exists p. p IN B /\ pholds d p)
      proof
        take {r | Not r IN B};
        thus FINITE {r | Not r IN B}
        proof
          (forall r y. Not r = Not y ==> r = y) /\ FINITE B [sufficient8] by (ASM_REWRITE_TAC [IN_ELIM_THM] THEN REWRITE_TAC [Not_DEF; form_INJ]), hyp, hyp2, hyp3, hyp4;
        qed by MATCH_MP_TAC FINITE_IMAGE_INJ, sufficient8;
        thus {r | Not r IN B} SUBSET A /\
        (forall d. exists p. p IN {r | Not r IN B} /\ pholds d p)
        proof
          (forall x. x IN B ==> (exists q. q IN A /\ x = Not q))
          ==> (forall x. Not x IN B ==> x IN A) /\
              (forall d. exists p. Not p IN B /\ pholds d p) [sufficient6]
          proof
            assume forall x. x IN B ==> (exists q. q IN A /\ x = Not q) [hyp5];
            thus forall x. Not x IN B ==> x IN A
            proof
              let x be form;
              (exists q. q IN A /\ Not x = Not q) ==> x IN A [sufficient7] by (REWRITE_TAC [Not_DEF; form_INJ] THEN MESON_TAC []), hyp, hyp2, hyp4, hyp5;
            qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), hyp, hyp2, hyp4, hyp5, sufficient7;
            thus forall d. exists p. Not p IN B /\ pholds d p by ASM_MESON_TAC [el 3 (CONJUNCTS PHOLDS)], hyp, hyp2, hyp4, hyp5;
          end;
          B SUBSET {Not q | q IN A}
          ==> {r | Not r IN B} SUBSET A /\
              (forall d. exists p. p IN {r | Not r IN B} /\ pholds d p) [sufficient5] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient6;
        qed by MATCH_MP_TAC, sufficient5, hyp3;
      end;
    end;
    (exists B.
         (FINITE B /\ B SUBSET {Not q | q IN A}) /\
         (forall d. exists r. r IN B /\ ~pholds d r))
    ==> (exists B.
             FINITE B /\
             B SUBSET A /\
             (forall d. exists p. p IN B /\ pholds d p)) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `B:form->bool` STRIP_ASSUME_TAC), hyp, sufficient4;
    ~(forall B.
          FINITE B /\ B SUBSET {Not q | q IN A}
          ==> (exists d. forall r. r IN B ==> pholds d r))
    ==> (exists B.
             FINITE B /\
             B SUBSET A /\
             (forall d. exists p. p IN B /\ pholds d p)) [sufficient2] by REWRITE_TAC [NOT_FORALL_THM; NOT_EXISTS_THM; NOT_IMP], sufficient3;
  qed by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] COMPACT_PROP))), hyp, sufficient2;
qed by SUBGOAL_THEN
  `~(?d. !r. r IN { Not q | q IN A } ==> pholds(d) r)` MP_TAC, hyp, first, second;
|miz}));;

let FINITE_DISJ_LEMMA = Miz3_inline.prove
 (`!A. FINITE(A) ==> ?ps. ALL (\p. p IN A) ps /\
                          !d. pholds(d) (ITLIST (||) ps False) <=>
                              ?p. p IN A /\ pholds d p`,
  ("@binding:Logic/fol_prop.ml:288:4:FINITE_DISJ_LEMMA:0", {miz|!A. (FINITE A
==> (exists ps.
         ALL (\p. p IN A) ps /\
         (forall d.
              pholds d (ITLIST (||) ps False) <=>
              (exists p. p IN A /\ pholds d p))))
proof
  (exists ps.
       ALL (\p. p IN {}) ps /\
       (forall d.
            pholds d (ITLIST (||) ps False) <=>
            (exists p. p IN {} /\ pholds d p))) /\
  (forall x s.
       (exists ps.
            ALL (\p. p IN s) ps /\
            (forall d.
                 pholds d (ITLIST (||) ps False) <=>
                 (exists p. p IN s /\ pholds d p)))
       ==> (exists ps.
                ALL (\p. p IN x INSERT s) ps /\
                (forall d.
                     pholds d (ITLIST (||) ps False) <=>
                     (exists p. p IN x INSERT s /\ pholds d p)))) [sufficient]
  proof
    thus exists ps.
        ALL (\p. p IN {}) ps /\
        (forall d.
             pholds d (ITLIST (||) ps False) <=>
             (exists p. p IN {} /\ pholds d p))
    proof
      take ([] :(form)list);
    qed by REWRITE_TAC [ALL; ITLIST; pholds; NOT_IN_EMPTY];
    thus forall x s.
        (exists ps.
             ALL (\p. p IN s) ps /\
             (forall d.
                  pholds d (ITLIST (||) ps False) <=>
                  (exists p. p IN s /\ pholds d p)))
        ==> (exists ps.
                 ALL (\p. p IN x INSERT s) ps /\
                 (forall d.
                      pholds d (ITLIST (||) ps False) <=>
                      (exists p. p IN x INSERT s /\ pholds d p)))
    proof
      now [sufficient2]
        let q be form;
        thus forall s.
            (exists ps.
                 ALL (\p. p IN s) ps /\
                 (forall d.
                      pholds d (ITLIST (||) ps False) <=>
                      (exists p. p IN s /\ pholds d p)))
            ==> (exists ps.
                     ALL (\p. p IN q INSERT s) ps /\
                     (forall d.
                          pholds d (ITLIST (||) ps False) <=>
                          (exists p. p IN q INSERT s /\ pholds d p)))
        proof
          let s be form->bool;
          now [sufficient3]
            let ps be (form)list;
            assume ALL (\p. p IN s) ps [hyp];
            assume forall d.
                pholds d (ITLIST (||) ps False) <=>
                (exists p. p IN s /\ pholds d p) [hyp2];
            thus exists ps.
                ALL (\p. p IN q INSERT s) ps /\
                (forall d.
                     pholds d (ITLIST (||) ps False) <=>
                     (exists p. p IN q INSERT s /\ pholds d p))
            proof
              take CONS q ps;
              ALL (\p. p = q \/ p IN s) ps /\
              (forall d.
                   pholds d q \/ (exists p. p IN s /\ pholds d p) <=>
                   (exists p. (p = q \/ p IN s) /\ pholds d p)) [sufficient5]
              proof
                thus ALL (\p. p = q \/ p IN s) ps
                proof
                  exists P.
                      (forall x. MEM x ps /\ P x ==> (\p. p = q \/ p IN s) x) /\ ALL P ps [sufficient6]
                  proof
                    take \p. p IN s;
                  qed by (ASM_REWRITE_TAC [] THEN MESON_TAC []), hyp, hyp2;
                qed by MATCH_MP_TAC ALL_IMP, sufficient6;
                thus forall d.
                    pholds d q \/ (exists p. p IN s /\ pholds d p) <=>
                    (exists p. (p = q \/ p IN s) /\ pholds d p) by MESON_TAC [], hyp, hyp2;
              end;
              (q IN q INSERT s /\ ALL (\p. p IN q INSERT s) ps) /\
              (forall d.
                   pholds d (q || ITLIST (||) ps False) <=>
                   (exists p. p IN q INSERT s /\ pholds d p)) [sufficient4] by ASM_REWRITE_TAC [PHOLDS; IN_INSERT], hyp, hyp2, sufficient5;
            qed by REWRITE_TAC [ALL; ITLIST], sufficient4;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `ps:form list` STRIP_ASSUME_TAC), sufficient3;
      end;
    qed by X_GEN_TAC `q:form`, sufficient2;
  end;
qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
|miz}));;

let COMPACT_DISJ = Miz3_inline.prove
 (`!A. (!d. ?p. p IN A /\ pholds d p)
       ==> ?ps. ALL (\p. p IN A) ps /\
                !d. pholds(d) (ITLIST (||) ps False)`,
  ("@binding:Logic/fol_prop.ml:303:4:COMPACT_DISJ:0", {miz|!A. ((forall d. exists p. p IN A /\ pholds d p)
==> (exists ps.
         ALL (\p. p IN A) ps /\
         (forall d. pholds d (ITLIST (||) ps False))))
proof
  let A be form->bool;
  now [sufficient2]
    let B be form->bool;
    thus FINITE B /\ B SUBSET A /\ (forall d. exists p. p IN B /\ pholds d p)
    ==> (exists ps.
             ALL (\p. p IN A) ps /\
             (forall d. pholds d (ITLIST (||) ps False)))
    proof
      now [sufficient3]
        assume B SUBSET A [hyp];
        assume forall d. exists p. p IN B /\ pholds d p [hyp2];
        thus FINITE B
        ==> (exists ps.
                 ALL (\p. p IN A) ps /\
                 (forall d. pholds d (ITLIST (||) ps False)))
        proof
          now [sufficient4]
            let ps be (form)list;
            assume ALL (\p. p IN B) ps [hyp3];
            assume forall d.
                pholds d (ITLIST (||) ps False) <=>
                (exists p. p IN B /\ pholds d p) [hyp4];
            thus exists ps.
                ALL (\p. p IN A) ps /\ (forall d. pholds d (ITLIST (||) ps False))
            proof
              exists P. (forall x. MEM x ps /\ P x ==> (\p. p IN A) x) /\ ALL P ps [sufficient7]
              proof
                take \p. p IN B;
              qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET]), hyp, hyp2, hyp3, hyp4;
              ALL (\p. p IN A) ps [sufficient6] by MATCH_MP_TAC ALL_IMP, sufficient7;
              ALL (\p. p IN A) ps /\ (forall d. pholds d (ITLIST (||) ps False)) [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient6;
            qed by EXISTS_TAC `ps:form list`, hyp, hyp2, hyp3, hyp4, sufficient5;
          end;
        qed by DISCH_THEN
          ((o) (X_CHOOSE_THEN `ps:form list` STRIP_ASSUME_TAC)
             (MATCH_MP FINITE_DISJ_LEMMA)), hyp, hyp2, sufficient4;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC), sufficient3;
  end;
  (exists B.
       FINITE B /\
       B SUBSET A /\
       (forall d. exists p. p IN B /\ pholds d p))
  ==> (exists ps.
           ALL (\p. p IN A) ps /\
           (forall d. pholds d (ITLIST (||) ps False))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `B:form->bool` MP_TAC), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_PROP_ALT)), sufficient;
|miz}));;

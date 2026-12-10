type ite = False | True | Atomic of int | Ite of ite*ite*ite;;

let rec norm e =
  match e with
    Ite(False,y,z) -> norm z
  | Ite(True,y,z) -> norm y
  | Ite(Atomic i,y,z) -> Ite(Atomic i,norm y,norm z)
  | Ite(Ite(u,v,w),y,z) -> norm(Ite(u,Ite(v,y,z),Ite(w,y,z)))
  | _ -> e;;

let ite_INDUCT,ite_RECURSION = define_type
 "ite = False | True | Atomic num | Ite ite ite ite";;

let eth = (Miz3_inline.undisch_theorem "@binding:Tutorial/HOL_as_a_functional_programming_language.ml:14:4:eth:0" {miz|(?(v:ite->ite->bool).
     (WF:(ite->ite->bool)->bool) (v:ite->ite->bool) /\
     (!(u:ite) (v':ite) (w:ite) (y:ite) (z:ite).
          (T:bool)
          ==> (!(y':ite).
                   (v:ite->ite->bool) (y':ite)
                   ((Ite:ite->ite->ite->ite) (u:ite)
                    ((Ite:ite->ite->ite->ite) (v':ite) (y:ite) (z:ite))
                   ((Ite:ite->ite->ite->ite) (w:ite) (y:ite) (z:ite)))
                   ==> (v:ite->ite->bool) (y':ite)
                       ((Ite:ite->ite->ite->ite)
                        ((Ite:ite->ite->ite->ite) (u:ite) (v':ite)
                        (w:ite))
                        (y:ite)
                       (z:ite)))) /\
     (!(y:ite) (z:ite).
          (T:bool)
          ==> (!(y':ite).
                   (v:ite->ite->bool) (y':ite) (z:ite)
                   ==> (v:ite->ite->bool) (y':ite)
                       ((Ite:ite->ite->ite->ite) (False:ite) (y:ite)
                       (z:ite)))) /\
     (!(y:ite) (z:ite).
          (T:bool)
          ==> (!(y':ite).
                   (v:ite->ite->bool) (y':ite) (y:ite)
                   ==> (v:ite->ite->bool) (y':ite)
                       ((Ite:ite->ite->ite->ite) (True:ite) (y:ite)
                       (z:ite)))) /\
     (!(i:num) (y:ite) (z:ite).
          (T:bool)
          ==> (v:ite->ite->bool) (z:ite)
              ((Ite:ite->ite->ite->ite) ((Atomic:num->ite) (i:num))
               (y:ite)
              (z:ite))) /\
     (!(i:num) (y:ite) (z:ite).
          (T:bool)
          ==> (v:ite->ite->bool) (y:ite)
              ((Ite:ite->ite->ite->ite) ((Atomic:num->ite) (i:num))
               (y:ite)
              (z:ite))))
==> (?(norm:ite->ite).
         (norm:ite->ite) (False:ite) = (False:ite) /\
         (norm:ite->ite) (True:ite) = (True:ite) /\
         (!(i:num).
              (norm:ite->ite) ((Atomic:num->ite) (i:num)) =
              (Atomic:num->ite) (i:num)) /\
         (!(y:ite) (z:ite).
              (norm:ite->ite)
              ((Ite:ite->ite->ite->ite) (False:ite) (y:ite) (z:ite)) =
              (norm:ite->ite) (z:ite)) /\
         (!(y:ite) (z:ite).
              (norm:ite->ite)
              ((Ite:ite->ite->ite->ite) (True:ite) (y:ite) (z:ite)) =
              (norm:ite->ite) (y:ite)) /\
         (!(i:num) (y:ite) (z:ite).
              (norm:ite->ite)
              ((Ite:ite->ite->ite->ite) ((Atomic:num->ite) (i:num))
               (y:ite)
              (z:ite)) =
              (Ite:ite->ite->ite->ite) ((Atomic:num->ite) (i:num))
              ((norm:ite->ite) (y:ite))
              ((norm:ite->ite) (z:ite))) /\
         (!(u:ite) (v:ite) (w:ite) (y:ite) (z:ite).
              (norm:ite->ite)
              ((Ite:ite->ite->ite->ite)
               ((Ite:ite->ite->ite->ite) (u:ite) (v:ite) (w:ite))
               (y:ite)
              (z:ite)) =
              (norm:ite->ite)
              ((Ite:ite->ite->ite->ite) (u:ite)
               ((Ite:ite->ite->ite->ite) (v:ite) (y:ite) (z:ite))
              ((Ite:ite->ite->ite->ite) (w:ite) (y:ite) (z:ite))))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (prove_general_recursive_function_exists\n     (parse_term\n        \"?norm. (norm False = False) /\\\\\\n         (norm True = True) /\\\\\\n         (!i. norm (Atomic i) = Atomic i) /\\\\\\n         (!y z. norm (Ite False y z) = norm z) /\\\\\\n         (!y z. norm (Ite True y z) = norm y) /\\\\\\n         (!i y z. norm (Ite (Atomic i) y z) =\\n                    Ite (Atomic i) (norm y) (norm z)) /\\\\\\n         (!u v w y z. norm (Ite (Ite u v w) y z) =\\n                        norm (Ite u (Ite v y z) (Ite w y z)))\")))";
|miz});;

let sizeof = define
 `(sizeof False = 1) /\
  (sizeof True = 1) /\
  (sizeof(Atomic i) = 1) /\
  (sizeof(Ite x y z) = sizeof x * (1 + sizeof y + sizeof z))`;;

let eth' =
  (Miz3_inline.theorem "@binding:Tutorial/HOL_as_a_functional_programming_language.ml:31:4:eth':0" {miz|exists norm.
    norm False = False /\
    norm True = True /\
    (forall i. norm (Atomic i) = Atomic i) /\
    (forall y z. norm (Ite False y z) = norm z) /\
    (forall y z. norm (Ite True y z) = norm y) /\
    (forall i y z.
         norm (Ite (Atomic i) y z) = Ite (Atomic i) (norm y) (norm z)) /\
    (forall u v w y z.
         norm (Ite (Ite u v w) y z) =
         norm (Ite u (Ite v y z) (Ite w y z)))
proof
  exists v.
      WF v /\
      (forall u v' w y z.
           true
           ==> (forall y'.
                    v y' (Ite u (Ite v' y z) (Ite w y z))
                    ==> v y' (Ite (Ite u v' w) y z))) /\
      (forall y z. true ==> (forall y'. v y' z ==> v y' (Ite False y z))) /\
      (forall y z. true ==> (forall y'. v y' y ==> v y' (Ite True y z))) /\
      (forall i y z. true ==> v z (Ite (Atomic i) y z)) /\
      (forall i y z. true ==> v y (Ite (Atomic i) y z)) [fact]
  proof
    take MEASURE sizeof;
  qed by (REWRITE_TAC [WF_MEASURE; MEASURE_LE; MEASURE; sizeof] THEN ARITH_TAC);
qed by ACCEPT_TAC eth, fact;
|miz});;

let norm = new_specification ["norm"] eth';;

let SIZEOF_INDUCT = (Miz3_inline.theorem "@binding:Tutorial/HOL_as_a_functional_programming_language.ml:40:4:SIZEOF_INDUCT:0" {miz|!(P:ite->bool).
    (!(x:ite).
         (!(y:ite).
              (sizeof:ite->num) (y:ite) < (sizeof:ite->num) (x:ite)
              ==> (P:ite->bool) (y:ite))
         ==> (P:ite->bool) (x:ite))
    ==> (!(x:ite). (P:ite->bool) (x:ite)) [1] by ACCEPT_TAC (REWRITE_RULE [WF_IND; MEASURE] (ISPEC (parse_term "sizeof") WF_MEASURE));
|miz});;

let SIZEOF_NZ = Miz3_inline.prove
 (`!e. ~(sizeof e = 0)`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:42:4:SIZEOF_NZ:0", {miz|forall e. ~(sizeof e = 0)
proof
  ~(sizeof False = 0) /\
  ~(sizeof True = 0) /\
  (forall a. ~(sizeof (Atomic a) = 0)) /\
  (forall a0 a1 a2.
       ~(sizeof a0 = 0) /\ ~(sizeof a1 = 0) /\ ~(sizeof a2 = 0)
       ==> ~(sizeof (Ite a0 a1 a2) = 0)) [sufficient] by SIMP_TAC [sizeof; ADD_EQ_0; MULT_EQ_0; ARITH];
qed by MATCH_MP_TAC ite_INDUCT, sufficient;
|miz}));;

let ITE_INDUCT = Miz3_inline.prove
 (`!P. P False /\
       P True /\
       (!i. P(Atomic i)) /\
       (!y z. P z ==> P(Ite False y z)) /\
       (!y z. P y ==> P(Ite True y z)) /\
       (!i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
       (!u v w x y z. P(Ite u (Ite v y z) (Ite w y z))
                      ==> P(Ite (Ite u v w) y z))
       ==> !e. P e`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:46:4:ITE_INDUCT:0", {miz|!P. (P False /\
P True /\
(forall i. P (Atomic i)) /\
(forall y z. P z ==> P (Ite False y z)) /\
(forall y z. P y ==> P (Ite True y z)) /\
(forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
(forall u v w (x:?143263) y z.
     P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z))
==> (forall e. P e))
proof
  let P be ite->bool;
  assume P False /\
  P True /\
  (forall i. P (Atomic i)) /\
  (forall y z. P z ==> P (Ite False y z)) /\
  (forall y z. P y ==> P (Ite True y z)) /\
  (forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
  (forall u v w (x:?143263) y z.
       P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z)) [hyp];
  P False [part] by MESON_TAC, hyp;
  P True [part2] by MESON_TAC, hyp;
  forall i. P (Atomic i) [part3] by MESON_TAC, hyp;
  forall y z. P z ==> P (Ite False y z) [part4] by MESON_TAC, hyp;
  forall y z. P y ==> P (Ite True y z) [part5] by MESON_TAC, hyp;
  forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z) [part6] by MESON_TAC, hyp;
  forall u v w (x:?143263) y z.
      P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z) [part7] by MESON_TAC, hyp;
  now [branch]
    let a1 a2 be ite;
    assume (forall y. sizeof y < sizeof False ==> P y) ==> P False [hyp2];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp3];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp4];
    assume forall y. sizeof y < sizeof (Ite False a1 a2) ==> P y [hyp5];
    thus P a2
    proof
      sizeof a2 < sizeof (Ite False a1 a2) [sufficient6] by (REWRITE_TAC [sizeof] THEN TRY ARITH_TAC);
      sizeof a2 < sizeof (Ite False a1 a2) [sufficient5] by POP_ASSUM_LIST (K ALL_TAC), hyp2, hyp3, hyp4, sufficient6;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp4, hyp5, sufficient5;
  end;
  now [branch2]
    let a2 a1 be ite;
    assume (forall y. sizeof y < sizeof True ==> P y) ==> P True [hyp6];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp7];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp8];
    assume forall y. sizeof y < sizeof (Ite True a1 a2) ==> P y [hyp9];
    thus P a1
    proof
      sizeof a1 < sizeof (Ite True a1 a2) [sufficient8] by (REWRITE_TAC [sizeof] THEN TRY ARITH_TAC);
      sizeof a1 < sizeof (Ite True a1 a2) [sufficient7] by POP_ASSUM_LIST (K ALL_TAC), hyp6, hyp7, hyp8, sufficient8;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp6, hyp7, hyp8, hyp9, sufficient7;
  end;
  now [branch3]
    let a be num;
    let a1 a2 be ite;
    assume (forall y. sizeof y < sizeof (Atomic a) ==> P y) ==> P (Atomic a) [hyp10];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp11];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp12];
    assume forall y. sizeof y < sizeof (Ite (Atomic a) a1 a2) ==> P y [hyp13];
    thus P a1 /\ P a2
    proof
      thus P a1
      proof
        sizeof a1 < 1 * (1 + sizeof a1 + sizeof a2) [sufficient14] by TRY ARITH_TAC;
        sizeof a1 < sizeof (Ite (Atomic a) a1 a2) [sufficient13] by REWRITE_TAC [sizeof], sufficient14;
        sizeof a1 < sizeof (Ite (Atomic a) a1 a2) [sufficient12] by POP_ASSUM_LIST (K ALL_TAC), hyp10, hyp11, hyp12, sufficient13;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, sufficient12;
      thus P a2
      proof
        sizeof a2 < 1 * (1 + sizeof a1 + sizeof a2) [sufficient11] by TRY ARITH_TAC;
        sizeof a2 < sizeof (Ite (Atomic a) a1 a2) [sufficient10] by REWRITE_TAC [sizeof], sufficient11;
        sizeof a2 < sizeof (Ite (Atomic a) a1 a2) [sufficient9] by POP_ASSUM_LIST (K ALL_TAC), hyp10, hyp11, hyp12, sufficient10;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, sufficient9;
    end;
  end;
  now [branch4]
    let a0 a1 a2 a1' a2' be ite;
    assume forall a1 a2.
        ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
        ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
        ==> P (Ite a0 a1 a2) [hyp14];
    assume forall a1' a2.
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
        ==> (forall y. sizeof y < sizeof (Ite a1 a1' a2) ==> P y)
        ==> P (Ite a1 a1' a2) [hyp15];
    assume forall a1 a2'.
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2) /\
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
        ==> (forall y. sizeof y < sizeof (Ite a2 a1 a2') ==> P y)
        ==> P (Ite a2 a1 a2') [hyp16];
    assume (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
    ==> P (Ite a0 a1 a2) [hyp17];
    assume (forall y. sizeof y < sizeof a1' ==> P y) ==> P a1' [hyp18];
    assume (forall y. sizeof y < sizeof a2' ==> P y) ==> P a2' [hyp19];
    assume forall y. sizeof y < sizeof (Ite (Ite a0 a1 a2) a1' a2') ==> P y [hyp20];
    thus P (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2'))
    proof
      ~(sizeof a0 * sizeof a1' = 0) /\ ~(sizeof a0 * sizeof a2' = 0) [sufficient21] by REWRITE_TAC [MULT_EQ_0; SIZEOF_NZ];
      sizeof a0 * sizeof a2 <
      (sizeof a0 * sizeof a1' + sizeof a0 * sizeof a2) +
      sizeof a0 * sizeof a2' [sufficient20] by MATCH_MP_TAC
        (ARITH_RULE `~(b = 0) /\ ~(c = 0) ==> a < (b + a) + c`), sufficient21;
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a1 * sizeof a1' +
      sizeof a0 * sizeof a1 * sizeof a2' +
      sizeof a0 * sizeof a1' * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a2' +
      sizeof a0 <
      sizeof a0 * sizeof a1' +
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a2' +
      sizeof a0 * sizeof a1 * sizeof a1' +
      sizeof a0 * sizeof a1 * sizeof a2' +
      sizeof a0 * sizeof a1' * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a2' +
      sizeof a0 [sufficient19] by REWRITE_TAC [ADD_ASSOC; LT_ADD_RCANCEL], sufficient20;
      sizeof a0 +
      (sizeof a0 * sizeof a1 +
       sizeof a0 * sizeof a1 * sizeof a1' +
       sizeof a0 * sizeof a1 * sizeof a2') +
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a1' +
      sizeof a0 * sizeof a2 * sizeof a2' <
      (sizeof a0 + sizeof a0 * sizeof a1 + sizeof a0 * sizeof a2) +
      (sizeof a0 * sizeof a1' +
       (sizeof a0 * sizeof a1) * sizeof a1' +
       (sizeof a0 * sizeof a2) * sizeof a1') +
      sizeof a0 * sizeof a2' +
      (sizeof a0 * sizeof a1) * sizeof a2' +
      (sizeof a0 * sizeof a2) * sizeof a2' [sufficient18] by REWRITE_TAC [MULT_AC; ADD_AC; LT_ADD_LCANCEL], sufficient19;
      sizeof a0 *
      (1 +
       sizeof a1 * (1 + sizeof a1' + sizeof a2') +
       sizeof a2 * (1 + sizeof a1' + sizeof a2')) <
      (sizeof a0 * (1 + sizeof a1 + sizeof a2)) *
      (1 + sizeof a1' + sizeof a2') [sufficient17] by REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES], sufficient18;
      sizeof (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2')) <
      sizeof (Ite (Ite a0 a1 a2) a1' a2') [sufficient16] by REWRITE_TAC [sizeof], sufficient17;
      sizeof (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2')) <
      sizeof (Ite (Ite a0 a1 a2) a1' a2') [sufficient15] by POP_ASSUM_LIST (K ALL_TAC), hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, sufficient16;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, sufficient15;
  end;
  (forall a1 a2.
       ((forall y. sizeof y < sizeof False ==> P y) ==> P False) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite False a1 a2) ==> P y)
       ==> P (Ite False a1 a2)) /\
  (forall a1 a2.
       ((forall y. sizeof y < sizeof True ==> P y) ==> P True) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite True a1 a2) ==> P y)
       ==> P (Ite True a1 a2)) /\
  (forall a a1 a2.
       ((forall y. sizeof y < sizeof (Atomic a) ==> P y)
        ==> P (Atomic a)) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite (Atomic a) a1 a2) ==> P y)
       ==> P (Ite (Atomic a) a1 a2)) /\
  (forall a0 a1 a2.
       (forall a1 a2.
            ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
            ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
            ==> P (Ite a0 a1 a2)) /\
       (forall a1' a2.
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
            ==> (forall y. sizeof y < sizeof (Ite a1 a1' a2) ==> P y)
            ==> P (Ite a1 a1' a2)) /\
       (forall a1 a2'.
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2) /\
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
            ==> (forall y. sizeof y < sizeof (Ite a2 a1 a2') ==> P y)
            ==> P (Ite a2 a1 a2'))
       ==> (forall a1' a2'.
                ((forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
                 ==> P (Ite a0 a1 a2)) /\
                ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
                ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
                ==> (forall y.
                         sizeof y < sizeof (Ite (Ite a0 a1 a2) a1' a2')
                         ==> P y)
                ==> P (Ite (Ite a0 a1 a2) a1' a2'))) [sufficient4] by POP_ASSUM_LIST
    (fun ths -> then_ (REPEAT STRIP_TAC) (FIRST (mapfilter MATCH_MP_TAC ths))), part, part2, part3, part4, part5, part6, part7, branch, branch2, branch3, branch4;
  forall a0 a1 a2.
      ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
      ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
      ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
      ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
      ==> P (Ite a0 a1 a2) [sufficient3] by MATCH_MP_TAC ite_INDUCT, sufficient4;
  ((forall y. sizeof y < sizeof False ==> P y) ==> P False) /\
  ((forall y. sizeof y < sizeof True ==> P y) ==> P True) /\
  (forall a.
       (forall y. sizeof y < sizeof (Atomic a) ==> P y) ==> P (Atomic a)) /\
  (forall a0 a1 a2.
       ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
       ==> P (Ite a0 a1 a2)) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, sufficient3;
  forall e. (forall y. sizeof y < sizeof e ==> P y) ==> P e [sufficient] by MATCH_MP_TAC ite_INDUCT, sufficient2;
qed by MATCH_MP_TAC SIZEOF_INDUCT, sufficient;
|miz}));;

let normalized = define
 `(normalized False <=> T) /\
  (normalized True <=> T) /\
  (normalized(Atomic a) <=> T) /\
  (normalized(Ite False x y) <=> F) /\
  (normalized(Ite True x y) <=> F) /\
  (normalized(Ite (Atomic a) x y) <=> normalized x /\ normalized y) /\
  (normalized(Ite (Ite u v w) x y) <=> F)`;;

let NORMALIZED_NORM = Miz3_inline.prove
 (`!e. normalized(norm e)`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:78:4:NORMALIZED_NORM:0", {miz|forall e. normalized (norm e)
proof
  normalized (norm False) /\
  normalized (norm True) /\
  (forall i. normalized (norm (Atomic i))) /\
  (forall y z. normalized (norm z) ==> normalized (norm (Ite False y z))) /\
  (forall y z. normalized (norm y) ==> normalized (norm (Ite True y z))) /\
  (forall i y z.
       normalized (norm y) /\ normalized (norm z)
       ==> normalized (norm (Ite (Atomic i) y z))) /\
  (forall u v w (x:?143263) y z.
       normalized (norm (Ite u (Ite v y z) (Ite w y z)))
       ==> normalized (norm (Ite (Ite u v w) y z))) [sufficient] by REWRITE_TAC [norm; normalized];
qed by MATCH_MP_TAC ITE_INDUCT, sufficient;
|miz}));;

let NORMALIZED_INDUCT = Miz3_inline.prove
 (`P False /\
   P True /\
   (!i. P (Atomic i)) /\
   (!i x y. P x /\ P y ==> P (Ite (Atomic i) x y))
   ==> !e. normalized e ==> P e`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:82:4:NORMALIZED_INDUCT:0", {miz|parameter P be ite->bool;
P False /\
P True /\
(forall i. P (Atomic i)) /\
(forall i x y. P x /\ P y ==> P (Ite (Atomic i) x y))
==> (forall e. normalized e ==> P e)
proof
  assume P False /\
  P True /\
  (forall i. P (Atomic i)) /\
  (forall i x y. P x /\ P y ==> P (Ite (Atomic i) x y)) [hyp];
  (forall a1 a2.
       (normalized False ==> P False) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite False a1 a2)
       ==> P (Ite False a1 a2)) /\
  (forall a1 a2.
       (normalized True ==> P True) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite True a1 a2)
       ==> P (Ite True a1 a2)) /\
  (forall a a1 a2.
       (normalized (Atomic a) ==> P (Atomic a)) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite (Atomic a) a1 a2)
       ==> P (Ite (Atomic a) a1 a2)) /\
  (forall a0 a1 a2.
       (forall a1 a2.
            (normalized a0 ==> P a0) /\
            (normalized a1 ==> P a1) /\
            (normalized a2 ==> P a2)
            ==> normalized (Ite a0 a1 a2)
            ==> P (Ite a0 a1 a2)) /\
       (forall a1' a2.
            (normalized a1 ==> P a1) /\
            (normalized a1' ==> P a1') /\
            (normalized a2 ==> P a2)
            ==> normalized (Ite a1 a1' a2)
            ==> P (Ite a1 a1' a2)) /\
       (forall a1 a2'.
            (normalized a2 ==> P a2) /\
            (normalized a1 ==> P a1) /\
            (normalized a2' ==> P a2')
            ==> normalized (Ite a2 a1 a2')
            ==> P (Ite a2 a1 a2'))
       ==> (forall a1' a2'.
                (normalized (Ite a0 a1 a2) ==> P (Ite a0 a1 a2)) /\
                (normalized a1' ==> P a1') /\
                (normalized a2' ==> P a2')
                ==> normalized (Ite (Ite a0 a1 a2) a1' a2')
                ==> P (Ite (Ite a0 a1 a2) a1' a2'))) [sufficient3] by ASM_MESON_TAC [normalized], hyp;
  forall a0 a1 a2.
      (normalized a0 ==> P a0) /\
      (normalized a1 ==> P a1) /\
      (normalized a2 ==> P a2)
      ==> normalized (Ite a0 a1 a2)
      ==> P (Ite a0 a1 a2) [sufficient2] by MATCH_MP_TAC ite_INDUCT, sufficient3;
  (normalized False ==> P False) /\
  (normalized True ==> P True) /\
  (forall a. normalized (Atomic a) ==> P (Atomic a)) /\
  (forall a0 a1 a2.
       (normalized a0 ==> P a0) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite a0 a1 a2)
       ==> P (Ite a0 a1 a2)) [sufficient] by ASM_REWRITE_TAC [normalized], hyp, sufficient2;
qed by MATCH_MP_TAC ite_INDUCT, sufficient;
|miz}));;

let holds = define
 `(holds v False <=> F) /\
  (holds v True <=> T) /\
  (holds v (Atomic i) <=> v(i)) /\
  (holds v (Ite b x y) <=> if holds v b then holds v x else holds v y)`;;

let HOLDS_NORM = Miz3_inline.prove
 (`!e v. holds v (norm e) <=> holds v e`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:97:4:HOLDS_NORM:0", {miz|forall e v. holds v (norm e) <=> holds v e
proof
  now [sufficient3]
    let u v w y z be ite;
    let v' be num->bool;
    assume forall v'.
        holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
        (if holds v' u
         then if holds v' v then holds v' y else holds v' z
         else if holds v' w then holds v' y else holds v' z) [hyp];
    thus (if holds v' u
     then if holds v' v then holds v' y else holds v' z
     else if holds v' w then holds v' y else holds v' z) <=>
    (if if holds v' u then holds v' v else holds v' w
     then holds v' y
     else holds v' z) by CONV_TAC TAUT, hyp;
  end;
  forall u v w y z.
      (forall v'.
           holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
           (if holds v' u
            then if holds v' v then holds v' y else holds v' z
            else if holds v' w then holds v' y else holds v' z))
      ==> (forall v'.
               (if holds v' u
                then if holds v' v then holds v' y else holds v' z
                else if holds v' w then holds v' y else holds v' z) <=>
               (if if holds v' u then holds v' v else holds v' w
                then holds v' y
                else holds v' z)) [sufficient2] by REPEAT STRIP_TAC, sufficient3;
  (forall v. holds v (norm False) <=> holds v False) /\
  (forall v. holds v (norm True) <=> holds v True) /\
  (forall i v. holds v (norm (Atomic i)) <=> holds v (Atomic i)) /\
  (forall y z.
       (forall v. holds v (norm z) <=> holds v z)
       ==> (forall v.
                holds v (norm (Ite False y z)) <=>
                holds v (Ite False y z))) /\
  (forall y z.
       (forall v. holds v (norm y) <=> holds v y)
       ==> (forall v.
                holds v (norm (Ite True y z)) <=> holds v (Ite True y z))) /\
  (forall i y z.
       (forall v. holds v (norm y) <=> holds v y) /\
       (forall v. holds v (norm z) <=> holds v z)
       ==> (forall v.
                holds v (norm (Ite (Atomic i) y z)) <=>
                holds v (Ite (Atomic i) y z))) /\
  (forall u v w (x:?143263) y z.
       (forall v'.
            holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
            holds v' (Ite u (Ite v y z) (Ite w y z)))
       ==> (forall v'.
                holds v' (norm (Ite (Ite u v w) y z)) <=>
                holds v' (Ite (Ite u v w) y z))) [sufficient] by SIMP_TAC [holds; norm], sufficient2;
qed by MATCH_MP_TAC ITE_INDUCT, sufficient;
|miz}));;

let taut = define
 `(taut (t,f) False <=> F) /\
  (taut (t,f) True <=> T) /\
  (taut (t,f) (Atomic i) <=> MEM i t) /\
  (taut (t,f) (Ite (Atomic i) x y) <=>
      if MEM i t then taut (t,f) x
      else if MEM i f then taut (t,f) y
      else taut (CONS i t,f) x /\ taut (t,CONS i f) y)`;;

let tautology = define `tautology e = taut([],[]) (norm e)`;;

let NORMALIZED_TAUT = Miz3_inline.prove
 (`!e. normalized e
       ==> !f t. (!a. ~(MEM a t /\ MEM a f))
                 ==> (taut (t,f) e <=>
                      !v. (!a. MEM a t ==> v(a)) /\ (!a. MEM a f ==> ~v(a))
                          ==> holds v e)`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:113:4:NORMALIZED_TAUT:0", {miz|!e. (normalized e
==> (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) e <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v e))))
proof
  forall f t.
      (forall a.
           ~((MEM :num->(num)list->bool) a t /\
             (MEM :num->(num)list->bool) a f))
      ==> (exists v.
               (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
               (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)) [branch]
  proof
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp];
    take \a. MEM a t;
  qed by ASM_MESON_TAC [], hyp;
  forall i f t.
      (forall a.
           ~((MEM :num->(num)list->bool) a t /\
             (MEM :num->(num)list->bool) a f))
      ==> ((MEM :num->(num)list->bool) i t <=>
           (forall v.
                (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                ==> v i)) [branch2]
  proof
    let i be num;
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp2];
    MEM i t
    ==> (forall v.
             (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
             ==> v i) [forward] by ASM_MESON_TAC [], hyp2;
    (forall v.
         (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
         ==> v i)
    ==> MEM i t [backward]
    proof
      (forall a. MEM a t ==> MEM a t) /\ (forall a. MEM a f ==> ~MEM a t) [sufficient4] by ASM_MESON_TAC [], hyp2;
    qed by DISCH_THEN MATCH_MP_TAC, hyp2, sufficient4;
  qed by EQ_TAC, forward, backward;
  forall i x y.
      (forall f t.
           (forall a. ~(MEM a t /\ MEM a f))
           ==> (taut (t,f) x <=>
                (forall v.
                     (forall a. MEM a t ==> v a) /\
                     (forall a. MEM a f ==> ~v a)
                     ==> holds v x))) /\
      (forall f t.
           (forall a. ~(MEM a t /\ MEM a f))
           ==> (taut (t,f) y <=>
                (forall v.
                     (forall a. MEM a t ==> v a) /\
                     (forall a. MEM a f ==> ~v a)
                     ==> holds v y)))
      ==> (forall f t.
               (forall a. ~(MEM a t /\ MEM a f))
               ==> ((if MEM i t
                     then taut (t,f) x
                     else if MEM i f
                          then taut (t,f) y
                          else taut (CONS i t,f) x /\ taut (t,CONS i f) y) <=>
                    (forall v.
                         (forall a. MEM a t ==> v a) /\
                         (forall a. MEM a f ==> ~v a)
                         ==> (if v i then holds v x else holds v y)))) [branch3]
  proof
    let i be num;
    let x y be ite;
    assume (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) x <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v x))) /\
    (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) y <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v y))) [hyp3];
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp4];
    now [sufficient5]
      assume ~MEM i t [hyp5];
      assume ~MEM i f [hyp6];
      thus taut (CONS i t,f) x /\ taut (t,CONS i f) y <=>
      (forall v.
           (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
           ==> (if v i then holds v x else holds v y))
      proof
        now [sufficient9]
          let v be num->bool;
          thus ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
           ==> holds v x) /\
          ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
           ==> holds v y) <=>
          (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
          ==> (if v i then holds v x else holds v y) by MESON_TAC [], hyp3, hyp4, hyp5, hyp6;
        end;
        (\v.
             ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
              ==> holds v x) /\
             ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
              ==> holds v y)) =
        (\v.
             (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
             ==> (if v i then holds v x else holds v y)) [sufficient8] by ABS_TAC, hyp3, hyp4, hyp5, hyp6, sufficient9;
        (forall v.
             ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
              ==> holds v x) /\
             ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
              ==> holds v y)) <=>
        (forall v.
             (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
             ==> (if v i then holds v x else holds v y)) [sufficient7] by AP_TERM_TAC, sufficient8;
        (forall v.
             (forall a. a = i \/ MEM a t ==> v a) /\
             (forall a. MEM a f ==> ~v a)
             ==> holds v x) /\
        (forall v.
             (forall a. MEM a t ==> v a) /\
             (forall a. a = i \/ MEM a f ==> ~v a)
             ==> holds v y) <=>
        (forall v.
             (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
             ==> (if v i then holds v x else holds v y)) [sufficient6] by ASM_REWRITE_TAC [AND_FORALL_THM], hyp3, hyp4, hyp5, hyp6, sufficient7;
      qed by ASM_SIMP_TAC
        [MEM;
        RIGHT_OR_DISTRIB;
        LEFT_OR_DISTRIB;
        MESON [] `(!a. ~(MEM a t /\ a = i)) <=> ~(MEM i t)`;
        MESON [] `(!a. ~(a = i /\ MEM a f)) <=> ~(MEM i f)`], hyp3, hyp4, hyp5, hyp6, sufficient6;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC [])), hyp3, hyp4, sufficient5;
  (forall f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> (exists v.
                (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                (forall a. (MEM :num->(num)list->bool) a f ==> ~v a))) /\
  (forall i f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ((MEM :num->(num)list->bool) i t <=>
            (forall v.
                 (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                 (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                 ==> v i))) /\
  (forall i x y.
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a.
                     ~((MEM :num->(num)list->bool) a t /\
                       (MEM :num->(num)list->bool) a f))
                ==> ((if (MEM :num->(num)list->bool) i t
                      then taut (t,f) x
                      else if (MEM :num->(num)list->bool) i f
                           then taut (t,f) y
                           else taut (CONS i t,f) x /\
                                taut (t,CONS i f) y) <=>
                     (forall v.
                          (forall a.
                               (MEM :num->(num)list->bool) a t ==> v a) /\
                          (forall a.
                               (MEM :num->(num)list->bool) a f ==> ~v a)
                          ==> (if v i then holds v x else holds v y))))) [sufficient3] by REPEAT CONJ_TAC, branch, branch2, branch3;
  (forall f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ~(forall v.
                 ~((forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                   (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)))) /\
  (forall i f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ((MEM :num->(num)list->bool) i t <=>
            (forall v.
                 (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                 (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                 ==> v i))) /\
  (forall i x y.
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a.
                     ~((MEM :num->(num)list->bool) a t /\
                       (MEM :num->(num)list->bool) a f))
                ==> ((if (MEM :num->(num)list->bool) i t
                      then taut (t,f) x
                      else if (MEM :num->(num)list->bool) i f
                           then taut (t,f) y
                           else taut (CONS i t,f) x /\
                                taut (t,CONS i f) y) <=>
                     (forall v.
                          (forall a.
                               (MEM :num->(num)list->bool) a t ==> v a) /\
                          (forall a.
                               (MEM :num->(num)list->bool) a f ==> ~v a)
                          ==> (if v i then holds v x else holds v y))))) [sufficient2] by REWRITE_TAC [NOT_FORALL_THM], sufficient3;
  (forall f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) False <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v False))) /\
  (forall f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) True <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v True))) /\
  (forall i f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) (Atomic i) <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v (Atomic i)))) /\
  (forall i x y.
       (forall f t.
            (forall a. ~(MEM a t /\ MEM a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. MEM a t ==> v a) /\
                      (forall a. MEM a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a. ~(MEM a t /\ MEM a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. MEM a t ==> v a) /\
                      (forall a. MEM a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a. ~(MEM a t /\ MEM a f))
                ==> (taut (t,f) (Ite (Atomic i) x y) <=>
                     (forall v.
                          (forall a. MEM a t ==> v a) /\
                          (forall a. MEM a f ==> ~v a)
                          ==> holds v (Ite (Atomic i) x y))))) [sufficient] by REWRITE_TAC [holds; taut], sufficient2;
qed by MATCH_MP_TAC NORMALIZED_INDUCT, sufficient;
|miz}));;

let TAUTOLOGY = Miz3_inline.prove
 (`!e. tautology e <=> !v. holds v e`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:131:4:TAUTOLOGY:0", {miz|forall e. tautology e <=> (forall v. holds v e) by MESON_TAC [tautology; HOLDS_NORM; NORMALIZED_TAUT; MEM; NORMALIZED_NORM];
|miz}));;

let HOLDS_BACK = Miz3_inline.prove
 (`!v. (F <=> holds v False) /\
       (T <=> holds v True) /\
       (!i. v i <=> holds v (Atomic i)) /\
       (!p. ~holds v p <=> holds v (Ite p False True)) /\
       (!p q. (holds v p /\ holds v q) <=> holds v (Ite p q False)) /\
       (!p q. (holds v p \/ holds v q) <=> holds v (Ite p True q)) /\
       (!p q. (holds v p <=> holds v q) <=>
                   holds v (Ite p q (Ite q False True))) /\
       (!p q. holds v p ==> holds v q <=> holds v (Ite p q True))`,
  ("@binding:Tutorial/HOL_as_a_functional_programming_language.ml:135:4:HOLDS_BACK:0", {miz|!v. ((false <=> holds v False) /\
(true <=> holds v True) /\
(forall i. v i <=> holds v (Atomic i)) /\
(forall p. ~holds v p <=> holds v (Ite p False True)) /\
(forall p q. holds v p /\ holds v q <=> holds v (Ite p q False)) /\
(forall p q. holds v p \/ holds v q <=> holds v (Ite p True q)) /\
(forall p q.
     (holds v p <=> holds v q) <=> holds v (Ite p q (Ite q False True))) /\
(forall p q. holds v p ==> holds v q <=> holds v (Ite p q True))) by (REWRITE_TAC [holds] THEN CONV_TAC TAUT);
|miz}));;

let COND_CONV = GEN_REWRITE_CONV I [COND_CLAUSES];;
let AND_CONV = GEN_REWRITE_CONV I [TAUT `(F /\ a <=> F) /\ (T /\ a <=> a)`];;
let OR_CONV = GEN_REWRITE_CONV I [TAUT `(F \/ a <=> a) /\ (T \/ a <=> T)`];;

let rec COMPUTE_DEPTH_CONV conv tm =
  if is_cond tm then
   (RATOR_CONV(LAND_CONV(COMPUTE_DEPTH_CONV conv)) THENC
    COND_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else if is_conj tm then
   (LAND_CONV (COMPUTE_DEPTH_CONV conv) THENC
    AND_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else if is_disj tm then
   (LAND_CONV (COMPUTE_DEPTH_CONV conv) THENC
    OR_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else
   (SUB_CONV (COMPUTE_DEPTH_CONV conv) THENC
    TRY_CONV(conv THENC COMPUTE_DEPTH_CONV conv)) tm;;

g `!v. v 1 \/ v 2 \/ v 3 \/ v 4 \/ v 5 \/ v 6 \/
       ~v 1 \/ ~v 2 \/ ~v 3 \/ ~v 4 \/ ~v 5 \/ ~v 6`;;

e(MP_TAC HOLDS_BACK THEN MATCH_MP_TAC MONO_FORALL THEN
  GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`v:num->bool`,`v:num->bool`) THEN
  REWRITE_TAC[GSYM TAUTOLOGY; tautology]);;

time e (GEN_REWRITE_TAC COMPUTE_DEPTH_CONV [norm; taut; MEM; ARITH_EQ]);;

ignore(b()); time e (REWRITE_TAC[norm; taut; MEM; ARITH_EQ]);;

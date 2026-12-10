(* ========================================================================= *)
(* Miller-Rabin strong pseudoprimes / probable primes.                       *)
(* ========================================================================= *)

needs "Library/primitive.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Miller-Rabin compositeness witnesses and pseudoprimes (including primes). *)
(* We treat even numbers as degenerately composite to any pseudoprime base,  *)
(* except for n = 2, which is considered a pseudoprime. This seems to give   *)
(* the cleanest relationhships, though we mainly care about the odd case.    *)
(* ------------------------------------------------------------------------- *)

let miller_rabin_composite = new_definition
 `miller_rabin_composite a n <=>
        if EVEN n then ~(n = 2) else
        let e = index 2 (n - 1) in
        let k = (n - 1) DIV 2 EXP e in
        ~(a EXP k == 1) (mod n) /\
        !i. i < e ==> ~((a EXP (2 EXP i * k) == n - 1) (mod n))`;;

let miller_rabin_pseudoprime = new_definition
 `miller_rabin_pseudoprime a n <=>
        n = 2 \/
        ODD n /\
        let e = index 2 (n - 1) in
        let k = (n - 1) DIV 2 EXP e in
        (a EXP k == 1) (mod n) \/
        ?i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n)`;;

let NOT_MILLER_RABIN_COMPOSITE = Miz3_inline.prove
 (`!a n. ~(miller_rabin_composite a n) <=> miller_rabin_pseudoprime a n`,
  ("@binding:Examples/miller_rabin.ml:33:4:NOT_MILLER_RABIN_COMPOSITE:0", {miz|forall a n.
    ~miller_rabin_composite a n <=> miller_rabin_pseudoprime a n
proof
  forall a n.
      ~(if EVEN n
        then ~(n = 2)
        else let e = index 2 (n - 1) in
             let k = (n - 1) DIV 2 EXP e in
             ~(a EXP k == 1) (mod n) /\
             (forall i.
                  i < e ==> ~(a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
      n = 2 \/
      ODD n /\
      (let e = index 2 (n - 1) in
       let k = (n - 1) DIV 2 EXP e in
       (a EXP k == 1) (mod n) \/
       (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) [sufficient]
  proof
    let a n be num;
    cases;
    suppose n = 2 [case_hyp];
    qed by ASM_REWRITE_TAC [ARITH], case_hyp;
    suppose ~(n = 2) [case_hyp2];
      ~(if EVEN n
        then true
        else let e = index 2 (n - 1) in
             let k = (n - 1) DIV 2 EXP e in
             ~(a EXP k == 1) (mod n) /\
             (forall i. i < e ==> ~(a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
      ODD n /\
      (let e = index 2 (n - 1) in
       let k = (n - 1) DIV 2 EXP e in
       (a EXP k == 1) (mod n) \/
       (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) [sufficient2]
      proof
        cases;
        suppose ODD n [case_hyp3];
          ~(let e = index 2 (n - 1) in
            let k = (n - 1) DIV 2 EXP e in
            ~(a EXP k == 1) (mod n) /\
            (forall i. i < e ==> ~(a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
          (let e = index 2 (n - 1) in
           let k = (n - 1) DIV 2 EXP e in
           (a EXP k == 1) (mod n) \/
           (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) [sufficient3] by (CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN MESON_TAC []), case_hyp2, case_hyp3;
        qed by ASM_REWRITE_TAC [GSYM NOT_ODD], case_hyp2, case_hyp3, sufficient3;
        suppose ~ODD n [case_hyp4];
        qed by ASM_REWRITE_TAC [GSYM NOT_ODD], case_hyp4;
      end;
    qed by ASM_REWRITE_TAC [ARITH], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [miller_rabin_composite; miller_rabin_pseudoprime], sufficient;
|miz}));;

let NOT_MILLER_RABIN_PSEUDOPRIME = Miz3_inline.prove
 (`!a n. ~(miller_rabin_pseudoprime a n) <=> miller_rabin_composite a n`,
  ("@binding:Examples/miller_rabin.ml:40:4:NOT_MILLER_RABIN_PSEUDOPRIME:0", {miz|forall a n.
    ~miller_rabin_pseudoprime a n <=> miller_rabin_composite a n by REWRITE_TAC [GSYM NOT_MILLER_RABIN_COMPOSITE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Primes are Miller-Rabin pseudoprimes to any coprime base.                 *)
(* An odd Miller-Rabin pseudoprime is a Fermat pseodoprime, and for an odd   *)
(* prime power the reverse is true (not more generally).                     *)
(* ------------------------------------------------------------------------- *)

let MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT = Miz3_inline.prove
 (`!a q. miller_rabin_pseudoprime a q /\ ~(q = 2)
         ==> (a EXP (q - 1) == 1) (mod q)`,
  ("@binding:Examples/miller_rabin.ml:50:4:MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT:0", {miz|!(a:num) (q:num). (miller_rabin_pseudoprime a q /\ ~(q = 2)
==> (a EXP (q - 1) == 1) (mod q))
proof
  let a q be num;
  now [sufficient]
    assume ~(q = 2) [hyp];
    thus miller_rabin_pseudoprime a q ==> (a EXP (q - 1) == 1) (mod q)
    proof
      cases;
      suppose q = 0 [case_hyp];
      qed by ASM_REWRITE_TAC [SUB_0; EXP; CONG_REFL], case_hyp;
      suppose ~(q = 0) [case_hyp2];
        ODD q /\
        (let e = index 2 (q - 1) in
         let k = (q - 1) DIV 2 EXP e in
         (a EXP k == 1) (mod q) \/
         (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)))
        ==> (a EXP (q - 1) == 1) (mod q) [sufficient2]
        proof
          ODD q /\
          ((a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) == 1) (mod q) \/
           (exists i.
                i < index 2 (q - 1) /\
                (a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) == q - 1)
                (mod q)))
          ==> (a EXP (q - 1) == 1) (mod q) [sufficient3]
          proof
            now [first]
              assume ODD q [hyp2];
              assume (a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) == 1) (mod q) [hyp3];
              thus (a EXP (q - 1) == 1) (mod q)
              proof
                (a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) EXP (2 EXP index 2 (q - 1)) ==
                 1)
                (mod q)
                ==> (a EXP (q - 1) == 1) (mod q) [sufficient4]
                proof
                  (a EXP (q - 1) ==
                   a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) EXP (2 EXP index 2 (q - 1)))
                  (mod q) [sufficient5]
                  proof
                    a EXP (q - 1) =
                    a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) EXP (2 EXP index 2 (q - 1)) [sufficient6]
                    proof
                      a EXP ((q - 1) DIV 2 EXP index 2 (q - 1)) EXP (2 EXP index 2 (q - 1)) =
                      a EXP (q - 1) [sufficient7]
                      proof
                        a EXP ((q - 1) DIV 2 EXP index 2 (q - 1) * 2 EXP index 2 (q - 1)) =
                        a EXP (q - 1) [sufficient8]
                        proof
                          (q - 1) DIV 2 EXP index 2 (q - 1) * 2 EXP index 2 (q - 1) = q - 1 [sufficient9] by REWRITE_TAC [GSYM DIVIDES_DIV_MULT; EXP_INDEX_DIVIDES];
                        qed by AP_TERM_TAC, sufficient9;
                      qed by REWRITE_TAC [EXP_EXP], sufficient8;
                    qed by CONV_TAC SYM_CONV, hyp, case_hyp2, hyp2, sufficient7;
                  qed by MATCH_MP_TAC EQ_IMP_CONG, sufficient6;
                qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CONG_TRANS), sufficient5;
              qed by FIRST_X_ASSUM
                ((o) ((o) MP_TAC (SPEC (parse_term "2 EXP (index 2 (q - 1))")))
                   (MATCH_MP CONG_EXP_1)), hyp, case_hyp2, hyp2, hyp3, sufficient4;
            end;
            now [second]
              let i be num;
              assume ODD q [hyp4];
              assume i < index 2 (q - 1) [hyp5];
              assume (a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) == q - 1) (mod q) [hyp6];
              thus (a EXP (q - 1) == 1) (mod q)
              proof
                q = 0 /\ a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) = 0 \/
                q divides a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) + 1
                ==> (a EXP (q - 1) == 1) (mod q) [sufficient10]
                proof
                  q divides a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) + 1
                  ==> (a EXP (q - 1) == 1) (mod q) [sufficient11]
                  proof
                    (a EXP (2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) EXP 2 == 1)
                    (mod q)
                    ==> (a EXP (q - 1) == 1) (mod q) [sufficient12]
                    proof
                      (a EXP ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) == 1)
                      (mod q)
                      ==> (a EXP (q - 1) == 1) (mod q) [sufficient13]
                      proof
                        (a EXP
                         ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) EXP
                         (2 EXP (index 2 (q - 1) - (i + 1))) ==
                         1)
                        (mod q)
                        ==> (a EXP (q - 1) == 1) (mod q) [sufficient14]
                        proof
                          (a EXP (q - 1) ==
                           a EXP
                           ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) EXP
                           (2 EXP (index 2 (q - 1) - (i + 1))))
                          (mod q) [sufficient15]
                          proof
                            a EXP (q - 1) =
                            a EXP
                            ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) EXP
                            (2 EXP (index 2 (q - 1) - (i + 1))) [sufficient16]
                            proof
                              a EXP
                              ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) EXP
                              (2 EXP (index 2 (q - 1) - (i + 1))) =
                              a EXP (q - 1) [sufficient17]
                              proof
                                a EXP
                                (((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) *
                                 2 EXP (index 2 (q - 1) - (i + 1))) =
                                a EXP (q - 1) [sufficient18]
                                proof
                                  ((2 EXP i * (q - 1) DIV 2 EXP index 2 (q - 1)) * 2) *
                                  2 EXP (index 2 (q - 1) - (i + 1)) =
                                  q - 1 [sufficient19]
                                  proof
                                    ((2 * 2 EXP i) * 2 EXP (index 2 (q - 1) - (i + 1))) *
                                    (q - 1) DIV 2 EXP index 2 (q - 1) =
                                    q - 1 [sufficient20]
                                    proof
                                      2 EXP (SUC i + index 2 (q - 1) - (i + 1)) *
                                      (q - 1) DIV 2 EXP index 2 (q - 1) =
                                      q - 1 [sufficient21]
                                      proof
                                        2 EXP index 2 (q - 1) * (q - 1) DIV 2 EXP index 2 (q - 1) = q - 1 [sufficient22] by (ONCE_REWRITE_TAC [MULT_SYM] THEN REWRITE_TAC [GSYM DIVIDES_DIV_MULT; EXP_INDEX_DIVIDES]), hyp, case_hyp2, hyp4, hyp5;
                                      qed by ASM_SIMP_TAC [ARITH_RULE (parse_term "i < j ==> SUC i + j - (i + 1) = j")], hyp, case_hyp2, hyp4, hyp5, sufficient22;
                                    qed by REWRITE_TAC [GSYM (CONJUNCT2 EXP); GSYM EXP_ADD], sufficient21;
                                  qed by REWRITE_TAC [ARITH_RULE (parse_term "((e * d) * 2) * f = ((2 * e) * f) * d")], sufficient20;
                                qed by AP_TERM_TAC, sufficient19;
                              qed by REWRITE_TAC [EXP_EXP], sufficient18;
                            qed by CONV_TAC SYM_CONV, hyp, case_hyp2, hyp4, hyp5, sufficient17;
                          qed by MATCH_MP_TAC EQ_IMP_CONG, sufficient16;
                        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CONG_TRANS), sufficient15;
                      qed by DISCH_THEN
                        ((o) ((o) MP_TAC (SPEC (parse_term "2 EXP (index 2 (q - 1) - (i + 1))")))
                           (MATCH_MP CONG_EXP_1)), hyp, case_hyp2, hyp4, hyp5, sufficient14;
                    qed by REWRITE_TAC [EXP_EXP], sufficient13;
                  qed by DISCH_THEN
                    ((o) MP_TAC
                       (MATCH_MP
                          (NUMBER_RULE
                             (parse_term "q divides (a + 1) ==> (a EXP 2 == 1) (mod q)")))), hyp, case_hyp2, hyp4, hyp5, sufficient12;
                qed by ASM_REWRITE_TAC [], hyp, case_hyp2, hyp4, hyp5, sufficient11;
              qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CONG_MINUS1])), hyp, case_hyp2, hyp4, hyp5, hyp6, sufficient10;
            end;
          qed by STRIP_TAC, hyp, case_hyp2, first, second;
        qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), hyp, case_hyp2, sufficient3;
      qed by ASM_REWRITE_TAC [miller_rabin_pseudoprime], hyp, case_hyp2, sufficient2;
    end;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient;
|miz}));;

let MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME_EXPLICIT = Miz3_inline.prove
 (`!a q. (?p k. prime p /\ ODD p /\ p EXP k = q)
         ==> (miller_rabin_pseudoprime a q <=> (a EXP (q - 1) == 1) (mod q))`,
  ("@binding:Examples/miller_rabin.ml:78:4:MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME_EXPLICIT:0", {miz|!(a:num) (q:num). ((exists p k. prime p /\ ODD p /\ p EXP k = q)
==> (miller_rabin_pseudoprime a q <=> (a EXP (q - 1) == 1) (mod q)))
proof
  let a q be num;
  assume exists p k. prime p /\ ODD p /\ p EXP k = q [hyp];
  miller_rabin_pseudoprime a q ==> (a EXP (q - 1) == 1) (mod q) [forward]
  proof
    ~(q = 2) [sufficient] by ASM_MESON_TAC [ODD_EXP; REWRITE_CONV [ARITH] (parse_term "ODD 2")], hyp;
  qed by MATCH_MP_TAC
    (REWRITE_RULE [IMP_CONJ_ALT] MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT), hyp, sufficient;
  (a EXP (q - 1) == 1) (mod q) ==> miller_rabin_pseudoprime a q [backward]
  proof
    (a EXP (q - 1) == 1) (mod q)
    ==> q = 2 \/
        ODD q /\
        (let e = index 2 (q - 1) in
         let k = (q - 1) DIV 2 EXP e in
         (a EXP k == 1) (mod q) \/
         (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q))) [sufficient2]
    proof
      now [sufficient3]
        let e k be num;
        assume index 2 (q - 1) = e [hyp2];
        assume (q - 1) DIV 2 EXP e = k [hyp3];
        thus (a EXP (q - 1) == 1) (mod q)
        ==> q = 2 \/
            ODD q /\
            ((a EXP k == 1) (mod q) \/
             (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)))
        proof
          assume (a EXP (q - 1) == 1) (mod q) [hyp4];
          ODD q /\
          ((a EXP k == 1) (mod q) \/
           (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q))) [sufficient4]
          proof
            thus ODD q by ASM_MESON_TAC [ODD_EXP], hyp, hyp2, hyp3, hyp4;
            thus (a EXP k == 1) (mod q) \/
            (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q))
            proof
              ((exists n. (\i. i <= e /\ (a EXP (2 EXP i * k) == 1) (mod q)) n)
               ==> (exists n.
                        (\i. i <= e /\ (a EXP (2 EXP i * k) == 1) (mod q)) n /\
                        (forall m.
                             m < n
                             ==> ~(\i. i <= e /\ (a EXP (2 EXP i * k) == 1) (mod q))
                                  m)))
              ==> (a EXP k == 1) (mod q) \/
                  (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)) [sufficient5]
              proof
                ((exists n. n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q))
                 ==> (exists n.
                          (n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q)) /\
                          (forall m.
                               m < n
                               ==> ~(m <= e /\ (a EXP (2 EXP m * k) == 1) (mod q)))))
                ==> (a EXP k == 1) (mod q) \/
                    (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)) [sufficient6]
                proof
                  exists n. n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q) [first]
                  proof
                    take e;
                    (a EXP (2 EXP e * k) == 1) (mod q) [sufficient7]
                    proof
                      (exists m.
                           2 EXP index 2 (q - 1) * m = q - 1 /\
                           (q - 1 = 0 \/ 2 = 1 \/ ~(2 divides m)))
                      ==> (a EXP (2 EXP e * k) == 1) (mod q) [sufficient8]
                      proof
                        (exists m.
                             2 EXP e * m = q - 1 /\ (q - 1 = 0 \/ 2 = 1 \/ ~(2 divides m)))
                        ==> (a EXP (2 EXP e * k) == 1) (mod q) [sufficient9]
                        proof
                          now [sufficient10]
                            let m be num;
                            assume q - 1 = 2 EXP e * m [hyp5];
                            thus (a EXP (2 EXP e * k) == 1) (mod q)
                            proof
                              (q - 1) DIV 2 EXP e = k ==> (a EXP (2 EXP e * k) == 1) (mod q) [sufficient11] by (ASM_SIMP_TAC [DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN ASM_MESON_TAC []), hyp, hyp2, hyp4, hyp5;
                            qed by UNDISCH_TAC (parse_term "(q - 1) DIV 2 EXP e = k"), hyp, hyp2, hyp3, hyp4, hyp5, sufficient11;
                          end;
                        qed by DISCH_THEN
                          (X_CHOOSE_THEN (parse_term "m:num") ((o) ((o) ASSUME_TAC SYM) CONJUNCT1)), hyp, hyp2, hyp3, hyp4, sufficient10;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient9;
                    qed by MP_TAC (ISPECL [parse_term "q - 1"; parse_term "2"] INDEX_DECOMPOSITION), hyp, hyp2, hyp3, hyp4, sufficient8;
                  qed by REWRITE_TAC [LE_REFL], sufficient7;
                  (exists n.
                       (n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q)) /\
                       (forall m.
                            m < n ==> ~(m <= e /\ (a EXP (2 EXP m * k) == 1) (mod q))))
                  ==> (a EXP k == 1) (mod q) \/
                      (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)) [second]
                  proof
                    forall n.
                        (n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q)) /\
                        (forall m.
                             m < n ==> ~(m <= e /\ (a EXP (2 EXP m * k) == 1) (mod q)))
                        ==> (a EXP k == 1) (mod q) \/
                            (exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q)) [sufficient12]
                    proof
                      let n be num;
                      cases;
                      suppose n = 0 [case_hyp];
                      qed by ASM_SIMP_TAC [EXP; MULT_CLAUSES], case_hyp;
                      suppose ~(n = 0) [case_hyp2];
                        assume (n <= e /\ (a EXP (2 EXP n * k) == 1) (mod q)) /\
                        (forall m. m < n ==> ~(m <= e /\ (a EXP (2 EXP m * k) == 1) (mod q))) [hyp6];
                        n <= e [part] by MESON_TAC, hyp6;
                        (a EXP (2 EXP n * k) == 1) (mod q) [part2] by MESON_TAC, hyp6;
                        forall m. m < n ==> ~(m <= e /\ (a EXP (2 EXP m * k) == 1) (mod q)) [part3] by MESON_TAC, hyp6;
                        exists i. i < e /\ (a EXP (2 EXP i * k) == q - 1) (mod q) [sufficient13]
                        proof
                          take n - 1;
                          thus n - 1 < e by ASM_ARITH_TAC, hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2, part3;
                          thus (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q)
                          proof
                            (n - 1 < n
                             ==> ~(n - 1 <= e /\ (a EXP (2 EXP (n - 1) * k) == 1) (mod q)))
                            ==> (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q) [sufficient14]
                            proof
                              n - 1 < n [first2] by ASM_ARITH_TAC, hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2;
                              ~(n - 1 <= e /\ (a EXP (2 EXP (n - 1) * k) == 1) (mod q))
                              ==> (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q) [second2]
                              proof
                                n - 1 <= e /\
                                ((a EXP (2 EXP (n - 1) * k) == 1) (mod q) \/
                                 (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q)) [sufficient15]
                                proof
                                  thus n - 1 <= e by ASM_ARITH_TAC, hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2;
                                  thus (a EXP (2 EXP (n - 1) * k) == 1) (mod q) \/
                                  (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q)
                                  proof
                                    now [sufficient16]
                                      let p j be num;
                                      thus prime p /\ ODD p /\ p EXP j = q
                                      ==> (a EXP (2 EXP (n - 1) * k) == 1) (mod q) \/
                                          (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q)
                                      proof
                                        cases;
                                        suppose p = 2 [case_hyp3];
                                        qed by ASM_REWRITE_TAC [ARITH], hyp2, hyp3, hyp4, case_hyp2, part, part2, case_hyp3;
                                        suppose ~(p = 2) [case_hyp4];
                                          now [sufficient17]
                                            assume prime p [hyp7];
                                            assume ODD p [hyp8];
                                            thus p EXP j = q
                                            ==> (a EXP (2 EXP (n - 1) * k) == 1) (mod q) \/
                                                (a EXP (2 EXP (n - 1) * k) == q - 1) (mod q)
                                            proof
                                              now [sufficient18]
                                                assume index 2 (p EXP j - 1) = e [hyp9];
                                                assume (p EXP j - 1) DIV 2 EXP e = k [hyp10];
                                                assume (a EXP (p EXP j - 1) == 1) (mod (p EXP j)) [hyp11];
                                                assume (a EXP (2 EXP n * k) == 1) (mod (p EXP j)) [hyp12];
                                                thus (a EXP (2 EXP (n - 1) * k) == 1) (mod (p EXP j)) \/
                                                (a EXP (2 EXP (n - 1) * k) == p EXP j - 1) (mod (p EXP j))
                                                proof
                                                  (a EXP (2 EXP (n - 1) * k) EXP 2 == 1) (mod (p EXP j)) [sufficient19]
                                                  proof
                                                    (a EXP ((2 * 2 EXP (n - 1)) * k) == 1) (mod (p EXP j)) [sufficient20] by (REWRITE_TAC [GSYM (CONJUNCT2 EXP)] THEN ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> SUC(n - 1) = n")]), hyp9, hyp10, hyp11, case_hyp2, part, hyp12, case_hyp4, hyp7, hyp8;
                                                  qed by REWRITE_TAC [EXP_EXP; ARITH_RULE (parse_term "(e * k) * 2 = (2 * e) * k")], sufficient20;
                                                qed by ASM_SIMP_TAC [GSYM CONG_SQUARE_1_PRIME_POWER], hyp9, hyp10, hyp11, case_hyp2, part, hyp12, case_hyp4, hyp7, hyp8, sufficient19;
                                              end;
                                            qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp2, hyp3, hyp4, case_hyp2, part, part2, case_hyp4, hyp7, hyp8, sufficient18;
                                          end;
                                        qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp2, hyp3, hyp4, case_hyp2, part, part2, case_hyp4, sufficient17;
                                      end;
                                    end;
                                  qed by FIRST_X_ASSUM
                                    (X_CHOOSE_THEN (parse_term "p:num")
                                       (X_CHOOSE_THEN (parse_term "j:num") MP_TAC)), hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2, sufficient16;
                                end;
                              qed by MATCH_MP_TAC (TAUT (parse_term "p /\\ (q \\/ r) ==> ~(p /\\ q) ==> r")), sufficient15;
                            qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2, first2, second2;
                          qed by FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1"))), hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2, part3, sufficient14;
                        end;
                      qed by DISJ2_TAC, hyp, hyp2, hyp3, hyp4, case_hyp2, part, part2, part3, sufficient13;
                    end;
                  qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient12;
                qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, first, second;
              qed by REWRITE_TAC [], sufficient6;
            qed by MP_TAC
              (fst
                 (EQ_IMP_RULE
                    (SPEC
                       (parse_term "\\i. i <= e /\\ (a EXP (2 EXP i * k) == 1) (mod q)")
                       num_WOP))), hyp, hyp2, hyp3, hyp4, sufficient5;
          end;
        qed by DISJ2_TAC, hyp, hyp2, hyp3, hyp4, sufficient4;
      end;
    qed by REPEAT LET_TAC, hyp, sufficient3;
  qed by REWRITE_TAC [miller_rabin_pseudoprime], sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let PRIME_IMP_MILLER_RABIN_PSEUDOPRIME = Miz3_inline.prove
 (`!a p. prime p /\ coprime(a,p) ==> miller_rabin_pseudoprime a p`,
  ("@binding:Examples/miller_rabin.ml:115:4:PRIME_IMP_MILLER_RABIN_PSEUDOPRIME:0", {miz|forall a p. prime p /\ coprime (a,p) ==> miller_rabin_pseudoprime a p
proof
  let a p be num;
  cases;
  suppose p = 2 [case_hyp];
  qed by ASM_REWRITE_TAC [miller_rabin_pseudoprime], case_hyp;
  suppose ~(p = 2) [case_hyp2];
    assume prime p /\ coprime (a,p) [hyp];
    ((exists p' k. prime p' /\ ODD p' /\ p' EXP k = p)
     ==> (miller_rabin_pseudoprime a p <=> (a EXP (p - 1) == 1) (mod p)))
    ==> miller_rabin_pseudoprime a p [sufficient]
    proof
      ((exists p' k. prime p' /\ ODD p' /\ p' EXP k = p)
       ==> miller_rabin_pseudoprime a p)
      ==> miller_rabin_pseudoprime a p [sufficient2]
      proof
        exists p' k. prime p' /\ ODD p' /\ p' EXP k = p [sufficient3] by (MAP_EVERY EXISTS_TAC [parse_term "p:num"; parse_term "1"] THEN ASM_MESON_TAC [PRIME_ODD; EXP_1]), case_hyp2, hyp;
      qed by DISCH_THEN MATCH_MP_TAC, case_hyp2, hyp, sufficient3;
    qed by ASM_SIMP_TAC [FERMAT_LITTLE_PRIME], case_hyp2, hyp, sufficient2;
  qed by W
    ((o)
       ((o) MP_TAC
          (PART_MATCH ((o) lhand rand)
             MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME_EXPLICIT)) snd), case_hyp2, hyp, sufficient;
end;
|miz}));;

let PRIME_IMP_MILLER_RABIN_PSEUDOPRIME_ALT = Miz3_inline.prove
 (`!a p. prime p /\ ~(p divides a) ==> miller_rabin_pseudoprime a p`,
  ("@binding:Examples/miller_rabin.ml:125:4:PRIME_IMP_MILLER_RABIN_PSEUDOPRIME_ALT:0", {miz|forall a p. prime p /\ ~(p divides a) ==> miller_rabin_pseudoprime a p by ASM_MESON_TAC
  [PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_IMP_MILLER_RABIN_PSEUDOPRIME];
|miz}));;

let MILLER_RABIN_COMPOSITE_IMP_COMPOSITE = Miz3_inline.prove
 (`!a p. coprime(a,p) /\ miller_rabin_composite a p ==> ~(prime p)`,
  ("@binding:Examples/miller_rabin.ml:130:4:MILLER_RABIN_COMPOSITE_IMP_COMPOSITE:0", {miz|forall a p. coprime (a,p) /\ miller_rabin_composite a p ==> ~prime p by (REWRITE_TAC [GSYM NOT_MILLER_RABIN_PSEUDOPRIME] THEN MESON_TAC [PRIME_IMP_MILLER_RABIN_PSEUDOPRIME]);
|miz}));;

let MILLER_RABIN_COMPOSITE_IMP_COMPOSITE_ALT = Miz3_inline.prove
 (`!a p. ~(p divides a) /\ miller_rabin_composite a p ==> ~(prime p)`,
  ("@binding:Examples/miller_rabin.ml:135:4:MILLER_RABIN_COMPOSITE_IMP_COMPOSITE_ALT:0", {miz|forall a p. ~(p divides a) /\ miller_rabin_composite a p ==> ~prime p by ASM_MESON_TAC
  [PRIME_COPRIME_EQ; COPRIME_SYM; MILLER_RABIN_COMPOSITE_IMP_COMPOSITE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other miscellaneous properties.                                           *)
(* ------------------------------------------------------------------------- *)

let MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME = Miz3_inline.prove
 (`!a p. miller_rabin_pseudoprime a p ==> p = 2 \/ coprime(a,p)`,
  ("@binding:Examples/miller_rabin.ml:144:4:MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME:0", {miz|forall a p. miller_rabin_pseudoprime a p ==> p = 2 \/ coprime (a,p)
proof
  let a p be num;
  cases;
  suppose p = 2 [case_hyp];
  qed by ASM_REWRITE_TAC [], case_hyp;
  suppose ~(p = 2) [case_hyp2];
    miller_rabin_pseudoprime a p ==> coprime (a,p) [sufficient]
    proof
      cases;
      suppose p = 1 [case_hyp3];
      qed by ASM_REWRITE_TAC [COPRIME_1], case_hyp3;
      suppose ~(p = 1) [case_hyp4];
        cases;
        suppose p = 0 [case_hyp5];
        qed by ASM_REWRITE_TAC [miller_rabin_pseudoprime; ARITH], case_hyp5;
        suppose ~(p = 0) [case_hyp6];
          (~(p = 2) ==> (a EXP (p - 1) == 1) (mod p)) ==> coprime (a,p) [sufficient2]
          proof
            (a EXP (p - 1) == 1) (mod p) ==> coprime (a,p) [sufficient3]
            proof
              coprime (a EXP (p - 1),p) ==> coprime (a,p) [sufficient4]
              proof
                coprime (a,p) \/ p - 1 = 0 ==> coprime (a,p) [sufficient5]
                proof
                  now [first]
                    assume p = 1 [hyp];
                    thus coprime (a,p) \/ p - 1 = 0 ==> coprime (a,p) by ASM_REWRITE_TAC [NUMBER_RULE (parse_term "coprime(a,1)")], hyp;
                  end;
                  coprime (a,p) \/ p - 1 = 0 ==> coprime (a,p) [second]
                  proof
                    now [sufficient6]
                      assume p - 1 = 0 [hyp2];
                      thus coprime (a,p) by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6, case_hyp4, hyp2;
                    end;
                  qed by STRIP_TAC, case_hyp2, case_hyp4, case_hyp6, case_hyp4, sufficient6;
                qed by ASM_CASES_TAC (parse_term "p = 1"), case_hyp2, case_hyp4, case_hyp6, first, second;
              qed by REWRITE_TAC [COPRIME_LEXP], sufficient5;
            qed by DISCH_THEN
              ((o) MP_TAC
                 (MATCH_MP (NUMBER_RULE (parse_term "(a == 1) (mod n) ==> coprime(a,n)")))), case_hyp2, case_hyp4, case_hyp6, sufficient4;
          qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp6, sufficient3;
        qed by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP
                (REWRITE_RULE [IMP_CONJ] MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT))), case_hyp2, case_hyp4, case_hyp6, sufficient2;
      end;
    end;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient;
end;
|miz}));;

let MILLER_RABIN_PSEUDOPRIME_CONG = Miz3_inline.prove
 (`!a b p.
        (a == b) (mod p)
        ==> (miller_rabin_pseudoprime a p <=> miller_rabin_pseudoprime b p)`,
  ("@binding:Examples/miller_rabin.ml:159:4:MILLER_RABIN_PSEUDOPRIME_CONG:0", {miz|forall a b p.
    (a == b) (mod p)
    ==> (miller_rabin_pseudoprime a p <=> miller_rabin_pseudoprime b p)
proof
  (forall a b p.
       (a == b) (mod p)
       ==> miller_rabin_pseudoprime a p
       ==> miller_rabin_pseudoprime b p) /\
  (forall a b p.
       (a == b) (mod p)
       ==> miller_rabin_pseudoprime b p
       ==> miller_rabin_pseudoprime a p) [sufficient]
  proof
    (forall a b p.
         (b == a) (mod p)
         ==> miller_rabin_pseudoprime a p
         ==> miller_rabin_pseudoprime b p) /\
    (forall a b p.
         (a == b) (mod p)
         ==> miller_rabin_pseudoprime b p
         ==> miller_rabin_pseudoprime a p) [sufficient2]
    proof
      (forall a b p.
           (b == a) (mod p)
           ==> miller_rabin_pseudoprime a p
           ==> miller_rabin_pseudoprime b p) /\
      (forall b a p.
           (a == b) (mod p)
           ==> miller_rabin_pseudoprime b p
           ==> miller_rabin_pseudoprime a p) [sufficient3]
      proof
        forall a b p.
            (b == a) (mod p)
            ==> miller_rabin_pseudoprime a p
            ==> miller_rabin_pseudoprime b p [sufficient4]
        proof
          let a b p be num;
          assume (b == a) (mod p) [hyp];
          p = 2 \/
          ODD p /\
          (let e = index 2 (p - 1) in
           let k = (p - 1) DIV 2 EXP e in
           (a EXP k == 1) (mod p) \/
           (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
          ==> p = 2 \/
              ODD p /\
              (let e = index 2 (p - 1) in
               let k = (p - 1) DIV 2 EXP e in
               (b EXP k == 1) (mod p) \/
               (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p))) [sufficient5]
          proof
            now [sufficient6]
              let e k be num;
              assume index 2 (p - 1) = e [hyp2];
              assume (p - 1) DIV 2 EXP e = k [hyp3];
              thus p = 2 \/
              ODD p /\
              ((a EXP k == 1) (mod p) \/
               (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
              ==> p = 2 \/
                  ODD p /\
                  ((b EXP k == 1) (mod p) \/
                   (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p)))
              proof
                (p = 2 ==> p = 2) /\
                (ODD p /\
                 ((a EXP k == 1) (mod p) \/
                  (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
                 ==> ODD p /\
                     ((b EXP k == 1) (mod p) \/
                      (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p)))) [sufficient7]
                proof
                  thus p = 2 ==> p = 2 by REWRITE_TAC [];
                  thus ODD p /\
                  ((a EXP k == 1) (mod p) \/
                   (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
                  ==> ODD p /\
                      ((b EXP k == 1) (mod p) \/
                       (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p)))
                  proof
                    cases;
                    suppose ODD p [case_hyp];
                      (a EXP k == 1) (mod p) \/
                      (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                      ==> (b EXP k == 1) (mod p) \/
                          (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p)) [sufficient8]
                      proof
                        ((a EXP k == 1) (mod p) ==> (b EXP k == 1) (mod p)) /\
                        ((exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                         ==> (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p))) [sufficient9]
                        proof
                          thus (a EXP k == 1) (mod p) ==> (b EXP k == 1) (mod p)
                          proof
                            (b EXP k == a EXP k) (mod p) [sufficient14] by ASM_SIMP_TAC [CONG_EXP], hyp;
                          qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CONG_TRANS), sufficient14;
                          thus (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                          ==> (exists i. i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p))
                          proof
                            forall i.
                                i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)
                                ==> i < e /\ (b EXP (2 EXP i * k) == p - 1) (mod p) [sufficient10]
                            proof
                              let i be num;
                              (i < e ==> i < e) /\
                              ((a EXP (2 EXP i * k) == p - 1) (mod p)
                               ==> (b EXP (2 EXP i * k) == p - 1) (mod p)) [sufficient11]
                              proof
                                (a EXP (2 EXP i * k) == p - 1) (mod p)
                                ==> (b EXP (2 EXP i * k) == p - 1) (mod p) [sufficient12]
                                proof
                                  (b EXP (2 EXP i * k) == a EXP (2 EXP i * k)) (mod p) [sufficient13] by ASM_SIMP_TAC [CONG_EXP], hyp;
                                qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CONG_TRANS), sufficient13;
                              qed by REWRITE_TAC [], sufficient12;
                            qed by MATCH_MP_TAC MONO_AND, sufficient11;
                          qed by MATCH_MP_TAC MONO_EXISTS, sufficient10;
                        end;
                      qed by MATCH_MP_TAC MONO_OR, sufficient9;
                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp, sufficient8;
                    suppose ~ODD p [case_hyp2];
                    qed by ASM_REWRITE_TAC [], case_hyp2;
                  end;
                end;
              qed by MATCH_MP_TAC MONO_OR, sufficient7;
            end;
          qed by REPEAT LET_TAC, hyp, sufficient6;
        qed by REWRITE_TAC [miller_rabin_pseudoprime], sufficient5;
      qed by REWRITE_TAC [], sufficient4;
    qed by GEN_REWRITE_TAC RAND_CONV [SWAP_FORALL_THM], sufficient3;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [CONG_SYM], sufficient2;
qed by REWRITE_TAC
  [FORALL_AND_THM;
  TAUT (parse_term "p ==> (q <=> r) <=> (p ==> q ==> r) /\\ (p ==> r ==> q)")], sufficient;
|miz}));;

let MILLER_RABIN_PSEUDOPRIME_1 = Miz3_inline.prove
 (`!p. ODD p ==> miller_rabin_pseudoprime 1 p`,
  ("@binding:Examples/miller_rabin.ml:178:4:MILLER_RABIN_PSEUDOPRIME_1:0", {miz|forall p. ODD p ==> miller_rabin_pseudoprime 1 p
proof
  forall p.
      ODD p
      ==> p = 2 \/
          ODD p /\
          (let e = index 2 (p - 1) in
           let k = (p - 1) DIV 2 EXP e in true) [sufficient] by (CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC []);
qed by REWRITE_TAC [miller_rabin_pseudoprime; EXP_ONE; CONG_REFL], sufficient;
|miz}));;

let MILLER_RABIN_PSEUDOPRIME_MOD_1 = Miz3_inline.prove
 (`!a. miller_rabin_pseudoprime a 1`,
  ("@binding:Examples/miller_rabin.ml:183:4:MILLER_RABIN_PSEUDOPRIME_MOD_1:0", {miz|forall a. miller_rabin_pseudoprime a 1
proof
  1 = 2 \/
  ODD 1 /\
  (let e = index 2 (1 - 1) in let k = (1 - 1) DIV 2 EXP e in true) [sufficient] by (CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC [ARITH]);
qed by REWRITE_TAC [miller_rabin_pseudoprime; CONG_MOD_1], sufficient;
|miz}));;

let MILLER_RABIN_PSEUDOPRIME_INVERSE_MOD = Miz3_inline.prove
 (`!a p. miller_rabin_pseudoprime a p
         ==> miller_rabin_pseudoprime (inverse_mod p a) p`,
  ("@binding:Examples/miller_rabin.ml:188:4:MILLER_RABIN_PSEUDOPRIME_INVERSE_MOD:0", {miz|!(a:num) (p:num). (miller_rabin_pseudoprime a p
==> miller_rabin_pseudoprime (inverse_mod p a) p)
proof
  let a p be num;
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [inverse_mod; miller_rabin_pseudoprime; ARITH], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    cases;
    suppose p = 2 [case_hyp3];
    qed by ASM_REWRITE_TAC [inverse_mod; miller_rabin_pseudoprime; ARITH], case_hyp3;
    suppose ~(p = 2) [case_hyp4];
      cases;
      suppose coprime (a,p) [case_hyp5];
        ODD p /\
        (let e = index 2 (p - 1) in
         let k = (p - 1) DIV 2 EXP e in
         (a EXP k == 1) (mod p) \/
         (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
        ==> ODD p /\
            (let e = index 2 (p - 1) in
             let k = (p - 1) DIV 2 EXP e in
             (inverse_mod p a EXP k == 1) (mod p) \/
             (exists i.
                  i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p))) [sufficient]
        proof
          now [sufficient2]
            let e k be num;
            assume index 2 (p - 1) = e [hyp];
            assume (p - 1) DIV 2 EXP e = k [hyp2];
            thus ODD p /\
            ((a EXP k == 1) (mod p) \/
             (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)))
            ==> ODD p /\
                ((inverse_mod p a EXP k == 1) (mod p) \/
                 (exists i.
                      i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p)))
            proof
              cases;
              suppose ODD p [case_hyp6];
                (a EXP k == 1) (mod p) \/
                (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                ==> (inverse_mod p a EXP k == 1) (mod p) \/
                    (exists i.
                         i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p)) [sufficient3]
                proof
                  ((a EXP k == 1) (mod p) ==> (inverse_mod p a EXP k == 1) (mod p)) /\
                  ((exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                   ==> (exists i.
                            i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p))) [sufficient4]
                  proof
                    thus (a EXP k == 1) (mod p) ==> (inverse_mod p a EXP k == 1) (mod p)
                    proof
                      (a EXP k * inverse_mod p a EXP k == 1) (mod p) [sufficient13]
                      proof
                        ((a * inverse_mod p a) EXP k == 1) (mod p) [sufficient14]
                        proof
                          (a * inverse_mod p a == 1) (mod p) [sufficient15] by (REWRITE_TAC [INVERSE_MOD_RMUL_EQ] THEN ASM_MESON_TAC [COPRIME_SYM]), case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6;
                        qed by MATCH_MP_TAC CONG_EXP_1, sufficient15;
                      qed by ASM_REWRITE_TAC [GSYM MULT_EXP], case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient14;
                    qed by MATCH_MP_TAC
                      (NUMBER_RULE
                         (parse_term
                            "(x * y == 1) (mod p) ==> (x == 1) (mod p) ==> (y == 1) (mod p)")), case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient13;
                    thus (exists i. i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p))
                    ==> (exists i.
                             i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p))
                    proof
                      forall i.
                          i < e /\ (a EXP (2 EXP i * k) == p - 1) (mod p)
                          ==> i < e /\ (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p) [sufficient5]
                      proof
                        let i be num;
                        (i < e ==> i < e) /\
                        ((a EXP (2 EXP i * k) == p - 1) (mod p)
                         ==> (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p)) [sufficient6]
                        proof
                          (a EXP (2 EXP i * k) == p - 1) (mod p)
                          ==> (inverse_mod p a EXP (2 EXP i * k) == p - 1) (mod p) [sufficient7]
                          proof
                            ((p - 1) EXP 2 == 1) (mod p) /\
                            (a EXP (2 EXP i * k) * inverse_mod p a EXP (2 EXP i * k) == 1) (mod p) [sufficient8]
                            proof
                              (a EXP (2 EXP i * k) * inverse_mod p a EXP (2 EXP i * k) == 1) (mod p) [sufficient9]
                              proof
                                ((a * inverse_mod p a) EXP (2 EXP i * k) == 1) (mod p) [sufficient10]
                                proof
                                  ((a * inverse_mod p a) EXP (2 EXP i * k) == 1 EXP (2 EXP i * k))
                                  (mod p) [sufficient11]
                                  proof
                                    (a * inverse_mod p a == 1) (mod p) [sufficient12] by (REWRITE_TAC [INVERSE_MOD_RMUL_EQ] THEN ASM_MESON_TAC [COPRIME_SYM]), case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6;
                                  qed by MATCH_MP_TAC CONG_EXP, sufficient12;
                                qed by SUBST1_TAC (SYM (SPEC (parse_term "2 EXP i * k") EXP_ONE)), case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient11;
                              qed by ASM_REWRITE_TAC [GSYM MULT_EXP], case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient10;
                            qed by ASM_REWRITE_TAC [CONG_MINUS1_SQUARED], case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient9;
                          qed by MATCH_MP_TAC
                            (NUMBER_RULE
                               (parse_term
                                  "(a EXP 2 == 1) (mod p) /\\ (x * y == 1) (mod p)\n      ==> (x == a) (mod p) ==> (y == a) (mod p)")), case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient8;
                        qed by REWRITE_TAC [], sufficient7;
                      qed by MATCH_MP_TAC MONO_AND, sufficient6;
                    qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
                  end;
                qed by MATCH_MP_TAC MONO_OR, sufficient4;
              qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp6, sufficient3;
              suppose ~ODD p [case_hyp7];
              qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, case_hyp5, hyp, hyp2, case_hyp7;
            end;
          end;
        qed by REPEAT LET_TAC, case_hyp2, case_hyp4, case_hyp5, sufficient2;
      qed by ASM_REWRITE_TAC [miller_rabin_pseudoprime], case_hyp2, case_hyp4, case_hyp5, sufficient;
      suppose ~coprime (a,p) [case_hyp8];
      qed by ASM_MESON_TAC [MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME], case_hyp2, case_hyp4, case_hyp8;
    end;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Simple bound on number of k'th powers with a given residue a.             *)
(* ------------------------------------------------------------------------- *)

let BOUND_POWER_RESIDUES_MODULO_ODD_COPRIME = Miz3_inline.prove
 (`!n a k.
        ODD n /\ coprime(k,n) /\ coprime(n,a)
        ==> CARD {x | x < n /\ (x EXP k == a) (mod n)}
            <= nproduct {p | prime p /\ p divides n} (\p. gcd(k,p - 1))`,
  ("@binding:Examples/miller_rabin.ml:223:4:BOUND_POWER_RESIDUES_MODULO_ODD_COPRIME:0", {miz|forall n a k.
    ODD n /\ coprime (k,n) /\ coprime (n,a)
    ==> CARD {x | x < n /\ (x EXP k == a) (mod n)} <=
        nproduct {p | prime p /\ p divides n} (\p. gcd (k,p - 1))
proof
  let n a k be num;
  cases;
  suppose k = 0 [case_hyp];
    ODD n /\ n = 1 /\ coprime (n,a)
    ==> CARD {x | x < n /\ (x EXP 0 == a) (mod n)} <=
        nproduct {p | prime p /\ p divides n} (\p. gcd (0,p - 1)) [sufficient]
    proof
      assume ODD n /\ n = 1 /\ coprime (n,a) [hyp];
      ODD n [part] by MESON_TAC, hyp;
      n = 1 [part2] by MESON_TAC, hyp;
      coprime (n,a) [part3] by MESON_TAC, hyp;
      CARD {x | x < 1 /\ (x EXP 0 == a) (mod 1)} <=
      nproduct {p | false} (\p. gcd (0,p - 1)) [sufficient2] by (ASM_REWRITE_TAC [EMPTY_GSPEC; NPRODUCT_CLAUSES] THEN REWRITE_TAC [CONG_MOD_1; CARD_NUMSEG_LT; LE_REFL]), case_hyp, part, part2, part3;
    qed by ASM_REWRITE_TAC
      [MESON [PRIME_1; DIVIDES_ONE] (parse_term "~(prime p /\\ p divides 1)")], case_hyp, part, part2, part3, sufficient2;
  qed by ASM_REWRITE_TAC [COPRIME_0], case_hyp, sufficient;
  suppose ~(k = 0) [case_hyp2];
    assume ODD n /\ coprime (k,n) /\ coprime (n,a) [hyp2];
    ODD n [part4] by MESON_TAC, hyp2;
    coprime (k,n) [part5] by MESON_TAC, hyp2;
    coprime (n,a) [part6] by MESON_TAC, hyp2;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
         ((((/\) :bool->bool->bool)
           ((num_coprime :num#num->bool)
            ((((,) :num->num->num#num) (n :num)) (a :num))))
          (((~) :bool->bool)
           ((((=) :num->num->bool) (k :num))
            ((NUMERAL :num->num) (_0 :num)))))))
       ((((HAS_SIZE) :(num->bool)->num->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool) (x :num)) (n :num)))
                (((((==) :num->num->(num->num->bool)->bool)
                   ((((EXP) :num->num->num) (x :num)) (k :num))) (a :num))
                 ((num_mod :num->num->num->bool) (n :num))))) (x :num)))))))
        ((((COND :bool->num->num->num)
           (((!) :(num->bool)->bool)
            (\(p :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                (((num_divides :num->num->bool) (p :num)) (n :num))))
              (((((==) :num->num->(num->num->bool)->bool)
                 ((((EXP) :num->num->num) (a :num))
                  ((((DIV) :num->num->num)
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num) (p :num))
                       ((((-) :num->num->num)
                         (((index :num->num->num) (p :num)) (n :num)))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((((-) :num->num->num) (p :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((num_gcd :num#num->num)
                    ((((,) :num->num->num#num) (k :num))
                     ((((*) :num->num->num)
                       ((((EXP) :num->num->num) (p :num))
                        ((((-) :num->num->num)
                          (((index :num->num->num) (p :num)) (n :num)))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((num_mod :num->num->num->bool)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (n :num)))))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num)) (n :num))))
                 (p :num)))))))
           (\(p :num).
            ((num_gcd :num#num->num)
             ((((,) :num->num->num#num) (k :num))
              ((((*) :num->num->num)
                ((((EXP) :num->num->num) (p :num))
                 ((((-) :num->num->num)
                   (((index :num->num->num) (p :num)) (n :num)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((-) :num->num->num) (p :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
         ((NUMERAL :num->num) (_0 :num))))))
     ((((<=) :num->num->bool)
       ((CARD :(num->bool)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<) :num->num->bool) (x :num)) (n :num)))
               (((((==) :num->num->(num->num->bool)->bool)
                  ((((EXP) :num->num->num) (x :num)) (k :num))) (a :num))
                ((num_mod :num->num->num->bool) (n :num))))) (x :num))))))))
      (((nproduct :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               (((num_divides :num->num->bool) (p :num)) (n :num))))
             (p :num)))))))
       (\(p :num).
        ((num_gcd :num#num->num)
         ((((,) :num->num->num#num) (k :num))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [sufficient3]
    proof
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool) (x :num)) (n :num)))
                  (((((==) :num->num->(num->num->bool)->bool)
                     ((((EXP) :num->num->num) (x :num)) (k :num))) (a :num))
                   ((num_mod :num->num->num->bool) (n :num))))) (x :num))))))))
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (x :num)) (n :num)))
                   (((((==) :num->num->(num->num->bool)->bool)
                      ((((EXP) :num->num->num) (x :num)) (k :num))) (a :num))
                    ((num_mod :num->num->num->bool) (n :num))))) (x :num))))))))
          ((((COND :bool->num->num->num)
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num)) (n :num))))
                (((((==) :num->num->(num->num->bool)->bool)
                   ((((EXP) :num->num->num) (a :num))
                    ((((DIV) :num->num->num)
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num) (p :num))
                         ((((-) :num->num->num)
                           (((index :num->num->num) (p :num)) (n :num)))
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((num_gcd :num#num->num)
                      ((((,) :num->num->num#num) (k :num))
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num) (p :num))
                          ((((-) :num->num->num)
                            (((index :num->num->num) (p :num)) (n :num)))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((num_mod :num->num->num->bool)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (n :num)))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num)) (n :num))))
                   (p :num)))))))
             (\(p :num).
              ((num_gcd :num#num->num)
               ((((,) :num->num->num#num) (k :num))
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num) (p :num))
                   ((((-) :num->num->num)
                     (((index :num->num->num) (p :num)) (n :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((-) :num->num->num) (p :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
           ((NUMERAL :num->num) (_0 :num))))))
       ((((<=) :num->num->bool)
         ((((COND :bool->num->num->num)
            (((!) :(num->bool)->bool)
             (\(p :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (((((==) :num->num->(num->num->bool)->bool)
                  ((((EXP) :num->num->num) (a :num))
                   ((((DIV) :num->num->num)
                     ((((*) :num->num->num)
                       ((((EXP) :num->num->num) (p :num))
                        ((((-) :num->num->num)
                          (((index :num->num->num) (p :num)) (n :num)))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((num_gcd :num#num->num)
                     ((((,) :num->num->num#num) (k :num))
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num) (p :num))
                         ((((-) :num->num->num)
                           (((index :num->num->num) (p :num)) (n :num)))
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((num_mod :num->num->num->bool)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (n :num)))))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (n :num))))
                  (p :num)))))))
            (\(p :num).
             ((num_gcd :num#num->num)
              ((((,) :num->num->num#num) (k :num))
               ((((*) :num->num->num)
                 ((((EXP) :num->num->num) (p :num))
                  ((((-) :num->num->num)
                    (((index :num->num->num) (p :num)) (n :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((-) :num->num->num) (p :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
          ((NUMERAL :num->num) (_0 :num))))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          ((num_gcd :num#num->num)
           ((((,) :num->num->num#num) (k :num))
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [sufficient4]
      proof
        ((((<=) :num->num->bool)
          ((((COND :bool->num->num->num)
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num)) (n :num))))
                (((((==) :num->num->(num->num->bool)->bool)
                   ((((EXP) :num->num->num) (a :num))
                    ((((DIV) :num->num->num)
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num) (p :num))
                         ((((-) :num->num->num)
                           (((index :num->num->num) (p :num)) (n :num)))
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((num_gcd :num#num->num)
                      ((((,) :num->num->num#num) (k :num))
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num) (p :num))
                          ((((-) :num->num->num)
                            (((index :num->num->num) (p :num)) (n :num)))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((num_mod :num->num->num->bool)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (n :num)))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num)) (n :num))))
                   (p :num)))))))
             (\(p :num).
              ((num_gcd :num#num->num)
               ((((,) :num->num->num#num) (k :num))
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num) (p :num))
                   ((((-) :num->num->num)
                     (((index :num->num->num) (p :num)) (n :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((-) :num->num->num) (p :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
           ((NUMERAL :num->num) (_0 :num))))
         (((nproduct :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num)) (n :num))))
                (p :num)))))))
          (\(p :num).
           ((num_gcd :num#num->num)
            ((((,) :num->num->num#num) (k :num))
             ((((-) :num->num->num) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [sufficient5]
        proof
          now [first]
            assume forall p.
                prime p /\ p divides n
                ==> (a EXP
                     ((p EXP (index p n - 1) * (p - 1)) DIV
                      gcd (k,p EXP (index p n - 1) * (p - 1))) ==
                     1)
                    (mod (p EXP index p n)) [hyp3];
            thus ((((<=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num)) (n :num))))
                     (p :num)))))))
               (\(p :num).
                ((num_gcd :num#num->num)
                 ((((,) :num->num->num#num) (k :num))
                  ((((*) :num->num->num)
                    ((((EXP) :num->num->num) (p :num))
                     ((((-) :num->num->num)
                       (((index :num->num->num) (p :num)) (n :num)))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((-) :num->num->num) (p :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num)) (n :num))))
                    (p :num)))))))
              (\(p :num).
               ((num_gcd :num#num->num)
                ((((,) :num->num->num#num) (k :num))
                 ((((-) :num->num->num) (p :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
            proof
              ((((=) :num->num->bool)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num)) (n :num))))
                       (p :num)))))))
                 (\(p :num).
                  ((num_gcd :num#num->num)
                   ((((,) :num->num->num#num) (k :num))
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num) (p :num))
                       ((((-) :num->num->num)
                         (((index :num->num->num) (p :num)) (n :num)))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((((-) :num->num->num) (p :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num)) (n :num))))
                      (p :num)))))))
                (\(p :num).
                 ((num_gcd :num#num->num)
                  ((((,) :num->num->num#num) (k :num))
                   ((((-) :num->num->num) (p :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [sufficient6]
              proof
                forall x.
                    x IN {p | prime p /\ p divides n}
                    ==> (\p. gcd (k,p EXP (index p n - 1) * (p - 1))) x =
                        (\p. gcd (k,p - 1)) x [sufficient7]
                proof
                  now [sufficient8]
                    let p be num;
                    thus p IN {p | prime p /\ p divides n}
                    ==> (\p. gcd (k,p EXP (index p n - 1) * (p - 1))) p =
                        (\p. gcd (k,p - 1)) p
                    proof
                      prime p /\ p divides n
                      ==> gcd (k,p EXP (index p n - 1) * (p - 1)) = gcd (k,p - 1) [sufficient9]
                      proof
                        assume prime p /\ p divides n [hyp4];
                        prime p [part7] by MESON_TAC, hyp4;
                        p divides n [part8] by MESON_TAC, hyp4;
                        coprime (k,p EXP (index p n - 1)) [sufficient10]
                        proof
                          coprime (k,p) \/ index p n - 1 = 0 [sufficient11]
                          proof
                            coprime (k,p) [sufficient12]
                            proof
                              coprime (k,n) ==> p divides n ==> coprime (k,p) [sufficient13] by CONV_TAC NUMBER_RULE, case_hyp2, part4, part6, hyp3, part7;
                            qed by MAP_EVERY UNDISCH_TAC
                              [parse_term "(p:num) divides n"; parse_term "coprime(k:num,n)"], case_hyp2, part4, part5, part6, hyp3, part7, part8, sufficient13;
                          qed by DISJ1_TAC, case_hyp2, part4, part5, part6, hyp3, part7, part8, sufficient12;
                        qed by REWRITE_TAC [COPRIME_REXP], sufficient11;
                      qed by MATCH_MP_TAC
                        (NUMBER_RULE (parse_term "coprime(k:num,a) ==> gcd(k,a * b) = gcd(k,b)")), case_hyp2, part4, part5, part6, hyp3, part7, part8, sufficient10;
                    qed by REWRITE_TAC [IN_ELIM_THM], sufficient9;
                  end;
                qed by X_GEN_TAC (parse_term "p:num"), case_hyp2, part4, part5, part6, hyp3, sufficient8;
              qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient7;
            qed by MATCH_MP_TAC EQ_IMP_LE, sufficient6;
          end;
          0 <= nproduct {p | prime p /\ p divides n} (\p. gcd (k,p - 1)) [second] by ASM_REWRITE_TAC [LE_0];
        qed by COND_CASES_TAC, case_hyp2, part4, part5, part6, first, second;
      qed by DISCH_THEN (fun th -> REWRITE_TAC [th]), case_hyp2, part4, part5, part6, sufficient5;
    qed by ASM_SIMP_TAC [HAS_SIZE], case_hyp2, part4, part5, part6, sufficient4;
  qed by MP_TAC
    (ISPECL [parse_term "n:num"; parse_term "a:num"; parse_term "k:num"]
       COUNT_ROOTS_MODULO_ODD_GEN), case_hyp2, part4, part5, part6, sufficient3;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General upper bound expression for the number of pseudoprime bases.       *)
(* ------------------------------------------------------------------------- *)

let MILLER_RABIN_PSEUDOPRIME_BOUND_GEN = Miz3_inline.prove
 (`!n s t v.
        ~(prime n) /\ 2 EXP s * t = n - 1 /\ ODD t /\
        (?p. prime p /\ p divides n /\ ~(2 EXP (v + 2) divides (p - 1)))
        ==> CARD {a | a < n /\ miller_rabin_pseudoprime a n}
            <= 2 * nproduct {p | prime p /\ p divides n}
                            (\p. 2 EXP v * gcd(t,p - 1))`,
  ("@binding:Examples/miller_rabin.ml:251:4:MILLER_RABIN_PSEUDOPRIME_BOUND_GEN:0", {miz|!(n:num) (s:num) (t:num) (v:num).
    ~(prime:num->bool) (n:num) /\
    2 EXP (s:num) * (t:num) = (n:num) - 1 /\
    (ODD:num->bool) (t:num) /\
    (?(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) (n:num) /\
         ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
          ((p:num) - 1))
    ==> (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        2 *
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             2 EXP (v:num) *
             (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [1]
proof
  !(s:num) (n:num) (v:num) (t:num).
      ~(prime:num->bool) (n:num) /\
      2 EXP (s:num) * (t:num) = (n:num) - 1 /\
      (ODD:num->bool) (t:num) /\
      (?(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num) /\
           ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
            ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [2]
  proof
    let s n v t be num;
    (EVEN:num->bool) (n:num)
    ==> ~(prime:num->bool) (n:num) /\
        2 EXP (s:num) * (t:num) = (n:num) - 1 /\
        (ODD:num->bool) (t:num) /\
        (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num) /\
             ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
              ((p:num) - 1))
    ==> (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        2 *
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             2 EXP (v:num) *
             (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [3]
    proof
      assume (EVEN:num->bool) (n:num) [4];
      (n:num) = 2
      ==> ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [5]
      proof
        assume (n:num) = 2 [6];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_2; miller_rabin_pseudoprime; GSYM NOT_EVEN]),4,6;
      ~((n:num) = 2)
      ==> ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [7]
      proof
        assume ~((n:num) = 2) [8];
        ~(prime:num->bool) (n:num) /\
        2 EXP (s:num) * (t:num) = (n:num) - 1 /\
        ~(EVEN:num->bool) (t:num) /\
        (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num) /\
             ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
              ((p:num) - 1))
        ==> (CARD:(num->bool)->num) {(a:num) | (F:bool)} <=
            2 *
            (nproduct:(num->bool)->(num->num)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)}
            (\(p:num).
                 2 EXP (v:num) *
                 (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EMPTY_GSPEC; CARD_CLAUSES; LE_0]),4,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_2; miller_rabin_pseudoprime; GSYM NOT_EVEN]),4,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 2")),4,5,7;
    (ODD:num->bool) (n:num)
    ==> ~(prime:num->bool) (n:num) /\
        2 EXP (s:num) * (t:num) = (n:num) - 1 /\
        (ODD:num->bool) (t:num) /\
        (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num) /\
             ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
              ((p:num) - 1))
    ==> (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        2 *
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             2 EXP (v:num) *
             (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [10]
    proof
      assume (ODD:num->bool) (n:num) [11];
      (n:num) = 0
      ==> (ODD:num->bool) (n:num) /\
          ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [12]
      proof
        assume (n:num) = 0 [13];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ODD]),13;
      ~((n:num) = 0)
      ==> (ODD:num->bool) (n:num) /\
          ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [14]
      proof
        assume ~((n:num) = 0) [15];
        (n:num) = 2
        ==> (ODD:num->bool) (n:num) /\
            ~(prime:num->bool) (n:num) /\
            2 EXP (s:num) * (t:num) = (n:num) - 1 /\
            (ODD:num->bool) (t:num) /\
            (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num) /\
                 ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                  ((p:num) - 1))
        ==> (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            2 *
            (nproduct:(num->bool)->(num->num)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)}
            (\(p:num).
                 2 EXP (v:num) *
                 (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [16]
        proof
          assume (n:num) = 2 [17];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),15,17;
        ~((n:num) = 2)
        ==> (ODD:num->bool) (n:num) /\
            ~(prime:num->bool) (n:num) /\
            2 EXP (s:num) * (t:num) = (n:num) - 1 /\
            (ODD:num->bool) (t:num) /\
            (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num) /\
                 ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                  ((p:num) - 1))
        ==> (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            2 *
            (nproduct:(num->bool)->(num->num)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)}
            (\(p:num).
                 2 EXP (v:num) *
                 (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [18]
        proof
          assume ~((n:num) = 2) [19];
          (t:num) = 0
          ==> (ODD:num->bool) (n:num) /\
              ~(prime:num->bool) (n:num) /\
              2 EXP (s:num) * (t:num) = (n:num) - 1 /\
              (ODD:num->bool) (t:num) /\
              (?(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num) /\
                   ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                    ((p:num) - 1))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              2 *
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)}
              (\(p:num).
                   2 EXP (v:num) *
                   (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [20]
          proof
            assume (t:num) = 0 [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ODD]),15,19,21;
          ~((t:num) = 0)
          ==> (ODD:num->bool) (n:num) /\
              ~(prime:num->bool) (n:num) /\
              2 EXP (s:num) * (t:num) = (n:num) - 1 /\
              (ODD:num->bool) (t:num) /\
              (?(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num) /\
                   ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                    ((p:num) - 1))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              2 *
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)}
              (\(p:num).
                   2 EXP (v:num) *
                   (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [22]
          proof
            assume ~((t:num) = 0) [23];
            (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num) /\
                 ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                  ((p:num) - 1))
            ==> (ODD:num->bool) (t:num)
            ==> 2 EXP (s:num) * (t:num) = (n:num) - 1
            ==> ~(prime:num->bool) (n:num)
            ==> (ODD:num->bool) (n:num)
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                2 *
                (nproduct:(num->bool)->(num->num)->num)
                {(p:num) | (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num)}
                (\(p:num).
                     2 EXP (v:num) *
                     (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [24]
            proof
              assume ?(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num) /\
                         ~(num_divides:num->num->bool)
                          (2 EXP ((v:num) + 2))
                          ((p:num) - 1) [25];
              assume (ODD:num->bool) (t:num) [26];
              assume 2 EXP (s:num) * (t:num) = (n:num) - 1 [27];
              assume ~(prime:num->bool) (n:num) [28];
              assume (ODD:num->bool) (n:num) [29];
              !(p:num).
                  ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                   ((p:num) - 1)
                  ==> (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (prime:num->bool) (p:num)
                  ==> (CARD:(num->bool)->num)
                      {(a:num) | (a:num) < (n:num) /\
                                 (miller_rabin_pseudoprime:num->num->bool)
                                 (a:num)
                                 (n:num)} <=
                      (CARD:(num->bool)->num)
                      {(a:num) | (a:num) < (n:num) /\
                                 ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (n:num))} +
                      (CARD:(num->bool)->num)
                      {(a:num) | (a:num) < (n:num) /\
                                 ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                                  (n:num) - 1)
                                 ((num_mod:num->num->num->bool)
                                 (n:num))} [30]
              proof
                let p be num;
                assume ~(num_divides:num->num->bool)
                        (2 EXP ((v:num) + 2))
                        ((p:num) - 1) [31];
                assume (num_divides:num->num->bool) (p:num) (n:num) [32];
                assume (prime:num->bool) (p:num) [33];
                !(a:num).
                    ~(((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                      ((num_mod:num->num->num->bool) (n:num)) /\
                      ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                       (n:num) - 1)
                      ((num_mod:num->num->num->bool) (n:num))) [34]
                proof
                  let a be num;
                  ~((p:num) = 2) [35]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_2; NOT_ODD]),15,19,23,29,28,27,26,33,32,31;
                  ((num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) (p:num) 2)
                  ==> (F:bool) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_PRIME; PRIME_2]),15,19,23,29,28,27,26,33,32,31,35;
                  ~(((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) /\
                    (num_divides:num->num->bool) (n:num)
                    ((a:num) EXP (2 EXP (v:num) * (t:num)) + 1)) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "p:num")))
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "!p. (a == 1) (mod n) /\\ n divides (a + 1)\n            ==> p divides n ==> p divides 2"))))),15,19,23,29,28,27,26,33,32,31,36;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONG_MINUS1]),15,19,23,29,28,27,26,33,32,31,37;
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((((INTER) :(num->bool)->(num->bool)->num->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (a :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((<) :num->num->bool) (y :num))
                                    (n :num))) (y :num))))))))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (a :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((<) :num->num->bool) (y :num))
                                   (n :num))) (y :num))))))))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num)))))))) (EMPTY :num->bool)) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. ~(Q x /\\ R x))\n        ==> {x | P x /\\ Q x} INTER {x | P x /\\ R x} = {}"))),15,19,23,29,28,27,26,33,32,31,34;
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (a :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((<) :num->num->bool) (y :num))
                                   (n :num))) (y :num))))))))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (a :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((<) :num->num->bool) (y :num))
                                    (n :num))) (y :num))))))))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num))))))))
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((((INTER) :(num->bool)->(num->bool)->num->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (a :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((<) :num->num->bool) (y :num))
                                      (n :num))) (y :num))))))))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num)))))))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (a :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(y :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((<) :num->num->bool) (y :num))
                                     (n :num))) (y :num))))))))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((((-) :num->num->num) (n :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num)))))))) (EMPTY :num->bool)))) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_RESTRICT; FINITE_NUMSEG_LT]),15,19,23,29,28,27,26,33,32,31,38;
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num))))))))
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((((INTER) :(num->bool)->(num->bool)->num->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num)))))))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((((-) :num->num->num) (n :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num)))))))) (EMPTY :num->bool)))) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | x IN {y | P y} /\\ Q x}")]),15,19,23,29,28,27,26,33,32,31,39;
                !(a:num).
                    (a:num) < (n:num) /\
                    (miller_rabin_pseudoprime:num->num->bool) (a:num)
                    (n:num)
                    ==> (a:num) < (n:num) /\
                        ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) \/
                        (a:num) < (n:num) /\
                        ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                         (n:num) - 1)
                        ((num_mod:num->num->num->bool) (n:num)) [41]
                proof
                  let a be num;
                  (miller_rabin_pseudoprime:num->num->bool) (a:num)
                  (n:num)
                  ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                      ((num_mod:num->num->num->bool) (n:num)) \/
                      ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                       (n:num) - 1)
                      ((num_mod:num->num->num->bool) (n:num)) [42]
                  proof
                    assume (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num) [43];
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) \/
                        ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                         (n:num) - 1)
                        ((num_mod:num->num->num->bool) (n:num)) [44]
                    proof
                      assume (num_coprime:num#num->bool)
                             ((a:num),(n:num)) [45];
                      (2 EXP (s:num) * (t:num)) DIV 2 EXP (s:num) =
                      (t:num) [46]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [DIV_MULT; EXP_EQ_0; ARITH_EQ]),15,19,23,29,28,27,26,33,32,31,45;
                      ((n:num) - 1) DIV 2 EXP (s:num) = (t:num) [47]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SYM (ASSUME (parse_term "2 EXP s * t = n - 1"))]),15,19,23,29,28,27,26,33,32,31,45,46;
                      ((a:num) EXP (t:num) == 1)
                      ((num_mod:num->num->num->bool) (n:num))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [48]
                      proof
                        assume ((a:num) EXP (t:num) == 1)
                               ((num_mod:num->num->num->bool) (n:num)) [49];
                        ((a:num) EXP (t:num) EXP (2 EXP (v:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) [50]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CONG_EXP_1]),15,19,23,29,28,27,26,33,32,31,45,49;
                        ((a:num) EXP ((t:num) * 2 EXP (v:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),15,19,23,29,28,27,26,33,32,31,45,49,50;
                        ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),15,19,23,29,28,27,26,33,32,31,45,49,51;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),15,19,23,29,28,27,26,33,32,31,45,49,52;
                      !(i:num).
                          ((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num))
                          ==> (i:num) < (s:num)
                          ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                               1)
                              ((num_mod:num->num->num->bool) (n:num)) \/
                              ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                               (n:num) - 1)
                              ((num_mod:num->num->num->bool) (n:num)) [53]
                      proof
                        let i be num;
                        assume ((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                                (n:num) - 1)
                               ((num_mod:num->num->num->bool) (n:num)) [54];
                        assume (i:num) < (s:num) [55];
                        (p:num) = 0 ==> (i:num) <= (v:num) [56]
                        proof
                          assume (p:num) = 0 [57];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),15,19,23,29,28,27,26,33,32,31,45,55,54,57;
                        ~((p:num) = 0) ==> (i:num) <= (v:num) [58]
                        proof
                          assume ~((p:num) = 0) [59];
                          (p:num) = 1 ==> (i:num) <= (v:num) [60]
                          proof
                            assume (p:num) = 1 [61];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,61;
                          ~((p:num) = 1) ==> (i:num) <= (v:num) [62]
                          proof
                            assume ~((p:num) = 1) [63];
                            ~((p:num) = 2) [64]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_2; NOT_EVEN]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63;
                            ~(num_divides:num->num->bool) (p:num) 2 [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_PRIME; PRIME_2]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,64;
                            ~((n:num) == 2)
                             ((num_mod:num->num->num->bool) (p:num)) [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NUMBER_RULE
     (parse_term "p divides n ==> ((n == m) (mod p) <=> p divides m)")]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,65;
                            ~((n:num) - 1 + 1 == 2)
                             ((num_mod:num->num->num->bool) (p:num)) [67]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; LE_1]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,66;
                            ~((n:num) - 1 == 1)
                             ((num_mod:num->num->num->bool) (p:num)) [68]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NUMBER_RULE (parse_term "(a == 1) (mod p) <=> (a + 1 == 2) (mod p)")]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,67;
                            (num_coprime:num#num->bool)
                            ((p:num),(a:num))
                            ==> (num_coprime:num#num->bool)
                                ((a:num),(p:num))
                            ==> ~((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [69]
                            proof
                              assume (num_coprime:num#num->bool)
                                     ((p:num),(a:num)) [70];
                              assume (num_coprime:num#num->bool)
                                     ((a:num),(p:num)) [71];
                              !(p':num).
                                  ~((p':num) = 2)
                                  ==> ((index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       (index:num->num->num) (p':num)
                                       (2 EXP (i:num)) +
                                       (index:num->num->num) (p':num)
                                       (t:num)) =
                                      ((index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       ((index:num->num->num) (p':num)
                                        (2 EXP (i:num)) +
                                        (index:num->num->num) (p':num)
                                        (t:num)) +
                                       (if 2 = (p':num) then 1 else 0)) [72]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [ADD_CLAUSES]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70;
                              ~((p:num) - 1 = 0 \/
                                2 = 1 \/
                                (v:num) + 2 <=
                                (index:num->num->num) 2 ((p:num) - 1))
                              ==> (index:num->num->num) 2
                                  ((order:num->num->num) (p:num)
                                  (a:num)) <=
                                  (index:num->num->num) 2 ((p:num) - 1) /\
                                  (index:num->num->num) 2
                                  ((order:num->num->num) (p:num)
                                  (a:num)) =
                                  (i:num) * 1 + 1
                              ==> (i:num) <= (v:num) [73]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),15,19,23,29,28,27,26,33,32,45,55,54,59,63,71,70;
                              ~((p:num) - 1 = 0 \/
                                2 = 1 \/
                                (v:num) + 2 <=
                                (index:num->num->num) 2 ((p:num) - 1))
                              ==> (index:num->num->num) 2
                                  ((order:num->num->num) (p:num)
                                  (a:num)) <=
                                  (index:num->num->num) 2 ((p:num) - 1) /\
                                  (index:num->num->num) 2
                                  ((order:num->num->num) (p:num)
                                  (a:num)) =
                                  ((index:num->num->num) 2
                                   (2 EXP (i:num)) +
                                   (index:num->num->num) 2 (t:num)) +
                                  1
                              ==> (i:num) <= (v:num) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INDEX_ZERO;
  DIVIDES_2;
  GSYM NOT_ODD;
  ADD_CLAUSES;
  INDEX_EXP;
  INDEX_REFL;
  PRIME_2;
  ARITH_LE]),15,19,23,29,28,27,26,33,32,45,55,54,59,63,71,70,73;
                              (index:num->num->num) 2
                              ((order:num->num->num) (p:num) (a:num)) <=
                              (index:num->num->num) 2 ((p:num) - 1) /\
                              (index:num->num->num) 2
                              ((order:num->num->num) (p:num) (a:num)) =
                              ((index:num->num->num) 2 (2 EXP (i:num)) +
                               (index:num->num->num) 2 (t:num)) +
                              1
                              ==> (i:num) <= (v:num) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [PRIMEPOW_DIVIDES_INDEX]))),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,74;
                              (index:num->num->num) 2
                              ((order:num->num->num) (p:num) (a:num)) <=
                              (index:num->num->num) 2 ((p:num) - 1) /\
                              ~((index:num->num->num) 2
                                ((order:num->num->num) (p:num) (a:num)) <=
                                (index:num->num->num) 2 (2 EXP (i:num)) +
                                (index:num->num->num) 2 (t:num)) /\
                              (index:num->num->num) 2
                              ((order:num->num->num) (p:num) (a:num)) <=
                              ((index:num->num->num) 2 (2 EXP (i:num)) +
                               (index:num->num->num) 2 (t:num)) +
                              (if 2 = 2 then 1 else 0)
                              ==> (i:num) <= (v:num) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "~(i <= n) /\\ i <= n + 1 <=> i = n + 1")]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,75;
                              ((!(p':num).
                                    ~((p':num) = 2)
                                    ==> ((index:num->num->num) (p':num)
                                         ((order:num->num->num) (p:num)
                                         (a:num)) <=
                                         (index:num->num->num) (p':num)
                                         (2 EXP (i:num)) +
                                         (index:num->num->num) (p':num)
                                         (t:num)) =
                                        ((index:num->num->num) (p':num)
                                         ((order:num->num->num) (p:num)
                                         (a:num)) <=
                                         ((index:num->num->num)
                                          (p':num)
                                          (2 EXP (i:num)) +
                                          (index:num->num->num)
                                          (p':num)
                                          (t:num)) +
                                         (if 2 = (p':num) then 1 else 0)))
                               ==> (index:num->num->num) 2
                                   ((order:num->num->num) (p:num)
                                   (a:num)) <=
                                   (index:num->num->num) 2
                                   ((p:num) - 1) /\
                                   ~((index:num->num->num) 2
                                     ((order:num->num->num) (p:num)
                                     (a:num)) <=
                                     (index:num->num->num) 2
                                     (2 EXP (i:num)) +
                                     (index:num->num->num) 2 (t:num)) /\
                                   (index:num->num->num) 2
                                   ((order:num->num->num) (p:num)
                                   (a:num)) <=
                                   ((index:num->num->num) 2
                                    (2 EXP (i:num)) +
                                    (index:num->num->num) 2 (t:num)) +
                                   (if 2 = 2 then 1 else 0))
                              ==> (i:num) <= (v:num) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,72,76;
                              (!(p':num).
                                   (prime:num->bool) (p':num)
                                   ==> (index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       (index:num->num->num) (p':num)
                                       ((p:num) - 1)) /\
                              ~(!(p':num).
                                    (prime:num->bool) (p':num)
                                    ==> (index:num->num->num) (p':num)
                                        ((order:num->num->num) (p:num)
                                        (a:num)) <=
                                        (index:num->num->num) (p':num)
                                        (2 EXP (i:num)) +
                                        (index:num->num->num) (p':num)
                                        (t:num)) /\
                              (!(p':num).
                                   (prime:num->bool) (p':num)
                                   ==> (index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       ((index:num->num->num) (p':num)
                                        (2 EXP (i:num)) +
                                        (index:num->num->num) (p':num)
                                        (t:num)) +
                                       (if 2 = (p':num) then 1 else 0))
                              ==> (i:num) <= (v:num) [78]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (MESON [PRIME_2]
           (parse_term
              "(!p. prime p ==> P p) /\\ ~(!p. prime p ==> Q p) /\\\n         (!p. prime p ==> R p)\n         ==> (!p. ~(p = 2) ==> (Q p <=> R p)) ==> P 2 /\\ ~Q 2 /\\ R 2"))))),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,77;
                              (!(p':num).
                                   (prime:num->bool) (p':num)
                                   ==> (index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       (index:num->num->num) (p':num)
                                       ((p:num) - 1)) /\
                              ~(!(p':num).
                                    (prime:num->bool) (p':num)
                                    ==> (index:num->num->num) (p':num)
                                        ((order:num->num->num) (p:num)
                                        (a:num)) <=
                                        (index:num->num->num) (p':num)
                                        (2 EXP (i:num)) +
                                        (index:num->num->num) (p':num)
                                        (t:num)) /\
                              (!(p':num).
                                   (prime:num->bool) (p':num)
                                   ==> (index:num->num->num) (p':num)
                                       ((order:num->num->num) (p:num)
                                       (a:num)) <=
                                       ((index:num->num->num) (p':num)
                                        (2 EXP (i:num)) +
                                        (index:num->num->num) (p':num)
                                        (t:num)) +
                                       (index:num->num->num) (p':num) 2)
                              ==> (i:num) <= (v:num) [79]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [INDEX_PRIME; PRIME_2]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,78;
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((p:num) - 1) /\
                              ~(num_divides:num->num->bool)
                               ((order:num->num->num) (p:num) (a:num))
                               (2 EXP (i:num) * (t:num)) /\
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((2 EXP (i:num) * (t:num)) * 2)
                              ==> (i:num) <= (v:num) [80]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [DIVIDES_INDEX;
  MULT_EQ_0;
  EXP_EQ_0;
  ARITH_EQ;
  ORDER_EQ_0;
  INDEX_MUL;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,79;
                              ((a:num) EXP ((p:num) - 1) == 1)
                              ((num_mod:num->num->num->bool) (p:num)) /\
                              ~((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                                1)
                               ((num_mod:num->num->num->bool) (p:num)) /\
                              ((a:num) EXP
                               ((2 EXP (i:num) * (t:num)) * 2) ==
                               1)
                              ((num_mod:num->num->num->bool) (p:num))
                              ==> (i:num) <= (v:num) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [ORDER_DIVIDES]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,80;
                              ((prime:num->bool) (p:num) /\
                               (num_coprime:num#num->bool)
                               ((a:num),(p:num))
                               ==> ((a:num) EXP ((p:num) - 1) == 1)
                                   ((num_mod:num->num->num->bool)
                                   (p:num)))
                              ==> ~((a:num) EXP
                                    (2 EXP (i:num) * (t:num)) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (p:num))
                              ==> ((a:num) EXP
                                   (2 EXP (i:num) * (t:num)) EXP
                                   2 ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (p:num))
                              ==> (i:num) <= (v:num) [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP; EXP_EXP; GSYM CONJ_ASSOC]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,81;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] FERMAT_LITTLE_PRIME)),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,71,70,82;
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num)) /\
                            (num_coprime:num#num->bool)
                            ((p:num),(a:num))
                            ==> ~((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,69;
                            ((num_divides:num->num->bool) (p:num)
                             (n:num) /\
                             (num_coprime:num#num->bool)
                             ((a:num),(n:num))
                             ==> (num_coprime:num#num->bool)
                                 ((a:num),(p:num)) /\
                                 (num_coprime:num#num->bool)
                                 ((p:num),(a:num)))
                            ==> ~((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,83;
                            ~((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                              1)
                             ((num_mod:num->num->num->bool) (p:num))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (NUMBER_RULE
     (parse_term
        "p divides n /\\ coprime(a,n)\n         ==> coprime(a:num,p) /\\ coprime(p,a)"))),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,84;
                            (~((n:num) - 1 == 1)
                              ((num_mod:num->num->num->bool) (p:num))
                             ==> ~((a:num) EXP
                                   (2 EXP (i:num) * (t:num)) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (p:num)))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,68,85;
                            (((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                              1)
                             ((num_mod:num->num->num->bool) (p:num))
                             ==> ((n:num) - 1 == 1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num)))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM CONTRAPOS_THM]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,86;
                            ((num_divides:num->num->bool) (p:num)
                             (n:num) /\
                             ((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                              1)
                             ((num_mod:num->num->num->bool) (p:num))
                             ==> ((n:num) - 1 == 1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num)))
                            ==> ((a:num) EXP
                                 (2 EXP (i:num) * (t:num)) EXP
                                 2 ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [88]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,87;
                            ((a:num) EXP
                             (2 EXP (i:num) * (t:num)) EXP
                             2 ==
                             1)
                            ((num_mod:num->num->num->bool) (p:num))
                            ==> (i:num) <= (v:num) [89]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "p:num")))
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "!p:num. (a == b) (mod n)\n                ==> p divides n /\\ (a == 1) (mod p)\n                    ==> (b == 1) (mod p)"))))),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,88;
                            ((num_divides:num->num->bool) (p:num)
                             (n:num) /\
                             (((n:num) - 1) EXP 2 == 1)
                             ((num_mod:num->num->num->bool) (n:num))
                             ==> ((a:num) EXP
                                  (2 EXP (i:num) * (t:num)) EXP
                                  2 ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num)))
                            ==> (i:num) <= (v:num) [90]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONG_MINUS1_SQUARED]),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,89;
                            (i:num) <= (v:num) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "p:num")))
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "!p:num. (a == b) (mod n)\n                ==> p divides n /\\ (b EXP 2 == 1) (mod n)\n                    ==> (a EXP 2 == 1) (mod p)"))))),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,90;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,59,63,91;
                          (i:num) <= (v:num) [92]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),15,19,23,29,28,27,26,33,32,31,45,55,54,59,60,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,59,92;
                        (i:num) <= (v:num) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),15,19,23,29,28,27,26,33,32,31,45,55,54,56,58;
                        !(d:num).
                            ((a:num) EXP
                             (2 EXP ((i:num) + (SUC:num->num) (d:num)) *
                              (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) [94]
                        proof
                          let d be num;
                          (((n:num) - 1) EXP 2 == 1)
                          ((num_mod:num->num->num->bool) (n:num)) [95]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONG_MINUS1_SQUARED]),15,19,23,29,28,27,26,33,32,31,45,55;
                          ((a:num) EXP (2 EXP (i:num) * (t:num)) EXP 2 ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)) [96]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "(x == a) (mod n) ==> (a EXP 2 == 1) (mod n)\n                     ==> (x EXP 2 == 1) (mod n)"))))),15,19,23,29,28,27,26,33,32,31,45,55,54,95;
                          ((a:num) EXP ((2 EXP (i:num) * (t:num)) * 2) ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)) [97]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM EXP_EXP]),15,19,23,29,28,27,26,33,32,31,45,55,54,96;
                          ((a:num) EXP
                           ((2 EXP (i:num) * (t:num)) * 2) EXP
                           (2 EXP (d:num)) ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)) [98]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_EXP_1),15,19,23,29,28,27,26,33,32,31,45,55,54,97;
                          ((a:num) EXP
                           (((2 EXP (i:num) * (t:num)) * 2) *
                            2 EXP (d:num)) ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)) [99]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM EXP_EXP]),15,19,23,29,28,27,26,33,32,31,45,55,54,98;
                          ((a:num) EXP
                           (2 EXP ((SUC:num->num) (i:num) + (d:num)) *
                            (t:num)) ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)) [100]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXP_ADD;
  EXP;
  ARITH_RULE (parse_term "((2 * i) * d) * t = ((i * t) * 2) * d")]),15,19,23,29,28,27,26,33,32,31,45,55,54,99;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i + SUC n = SUC i + n")]),15,19,23,29,28,27,26,33,32,31,45,55,54,100;
                        (?(d:num).
                             (v:num) = (i:num) + (SUC:num->num) (d:num))
                        ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) [101]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),15,19,23,29,28,27,26,33,32,31,45,55,54,94;
                        (i:num) < (v:num)
                        ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) [102]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_EXISTS]),15,19,23,29,28,27,26,33,32,31,45,55,54,101;
                        (i:num) = (v:num)
                        ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num)) [103]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),15,19,23,29,28,27,26,33,32,31,45,55,54;
                        ((i:num) < (v:num)
                         ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                              1)
                             ((num_mod:num->num->num->bool) (n:num))) /\
                        ((i:num) = (v:num)
                         ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                              (n:num) - 1)
                             ((num_mod:num->num->num->bool) (n:num))) [104]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,102,103;
                        (i:num) < (v:num) \/ (i:num) = (v:num)
                        ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) \/
                            ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num)) [105]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_OR),15,19,23,29,28,27,26,33,32,31,45,55,54,104;
                        (i:num) <= (v:num)
                        ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) \/
                            ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num)) [106]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [ARITH_RULE (parse_term "i:num <= v <=> i < v \\/ i = v")]),15,19,23,29,28,27,26,33,32,31,45,55,54,105;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i:num <= v") MP_TAC),15,19,23,29,28,27,26,33,32,31,45,55,54,93,106;
                      (?(i:num).
                           (i:num) < (s:num) /\
                           ((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                            (n:num) - 1)
                           ((num_mod:num->num->num->bool) (n:num)))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num") STRIP_ASSUME_TAC)),15,19,23,29,28,27,26,33,32,31,45,53;
                      ((a:num) EXP (t:num) == 1)
                      ((num_mod:num->num->num->bool) (n:num)) \/
                      (?(i:num).
                           (i:num) < (s:num) /\
                           ((a:num) EXP (2 EXP (i:num) * (t:num)) ==
                            (n:num) - 1)
                           ((num_mod:num->num->num->bool) (n:num)))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),15,19,23,29,28,27,26,33,32,31,45,48,107;
                      ((a:num) EXP (((n:num) - 1) DIV 2 EXP (s:num)) ==
                       1)
                      ((num_mod:num->num->num->bool) (n:num)) \/
                      (?(i:num).
                           (i:num) < (s:num) /\
                           ((a:num) EXP
                            (2 EXP (i:num) *
                             ((n:num) - 1) DIV 2 EXP (s:num)) ==
                            (n:num) - 1)
                           ((num_mod:num->num->num->bool) (n:num)))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(n - 1) DIV 2 EXP s = t") SUBST_ALL_TAC),15,19,23,29,28,27,26,33,32,31,45,47,108;
                      (let (e:num) = (s:num) in
                       let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                       ((a:num) EXP (k:num) == 1)
                       ((num_mod:num->num->num->bool) (n:num)) \/
                       (?(i:num).
                            (i:num) < (e:num) /\
                            ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num))))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),15,19,23,29,28,27,26,33,32,31,45,109;
                      (index:num->num->num) 2 ((n:num) - 1) = (s:num)
                      ==> (let (e:num) =
                               (index:num->num->num) 2 ((n:num) - 1) in
                           let (k:num) =
                               ((n:num) - 1) DIV 2 EXP (e:num) in
                           ((a:num) EXP (k:num) == 1)
                           ((num_mod:num->num->num->bool) (n:num)) \/
                           (?(i:num).
                                (i:num) < (e:num) /\
                                ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                                 (n:num) - 1)
                                ((num_mod:num->num->num->bool) (n:num))))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),15,19,23,29,28,27,26,33,32,31,45,110;
                      ((2 = 0 ==> (s:num) = 0)
                       ==> ~(num_divides:num->num->bool) 2 (t:num)
                       ==> (index:num->num->num) 2 ((n:num) - 1) =
                           (s:num))
                      ==> (n:num) = 2 \/
                          (ODD:num->bool) (n:num) /\
                          (let (e:num) =
                               (index:num->num->num) 2 ((n:num) - 1) in
                           let (k:num) =
                               ((n:num) - 1) DIV 2 EXP (e:num) in
                           ((a:num) EXP (k:num) == 1)
                           ((num_mod:num->num->num->bool) (n:num)) \/
                           (?(i:num).
                                (i:num) < (e:num) /\
                                ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                                 (n:num) - 1)
                                ((num_mod:num->num->num->bool) (n:num))))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_EQ; DIVIDES_2; NOT_EVEN]),15,19,23,29,28,27,26,33,32,31,45,111;
                      (n:num) = 2 \/
                      (ODD:num->bool) (n:num) /\
                      (let (e:num) =
                           (index:num->num->num) 2 ((n:num) - 1) in
                       let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                       ((a:num) EXP (k:num) == 1)
                       ((num_mod:num->num->num->bool) (n:num)) \/
                       (?(i:num).
                            (i:num) < (e:num) /\
                            ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num))))
                      ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                          ((num_mod:num->num->num->bool) (n:num)) \/
                          ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                           (n:num) - 1)
                          ((num_mod:num->num->num->bool) (n:num)) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] INDEX_UNIQUE)))),15,19,23,29,28,27,26,33,32,31,45,112;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [miller_rabin_pseudoprime]))),15,19,23,29,28,27,26,33,32,31,43,45,113;
                    (n:num) = 2 \/
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) \/
                        ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                         (n:num) - 1)
                        ((num_mod:num->num->num->bool) (n:num)) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,19,23,29,28,27,26,33,32,31,43,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME))),15,19,23,29,28,27,26,33,32,31,43,114;
                  (a:num) < (n:num) /\
                  (miller_rabin_pseudoprime:num->num->bool) (a:num)
                  (n:num)
                  ==> ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                      ((num_mod:num->num->num->bool) (n:num)) \/
                      ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                       (n:num) - 1)
                      ((num_mod:num->num->num->bool) (n:num)) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC CONJUNCT2)),15,19,23,29,28,27,26,33,32,31,42;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),15,19,23,29,28,27,26,33,32,31,115;
                !(x:num).
                    (x:num) < (n:num) /\
                    (miller_rabin_pseudoprime:num->num->bool) (x:num)
                    (n:num)
                    ==> (x:num) < (n:num) /\
                        ((x:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                        ((num_mod:num->num->num->bool) (n:num)) \/
                        (x:num) < (n:num) /\
                        ((x:num) EXP (2 EXP (v:num) * (t:num)) ==
                         (n:num) - 1)
                        ((num_mod:num->num->num->bool) (n:num)) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),15,19,23,29,28,27,26,33,32,31,41;
                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (a :num))
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(y :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((<) :num->num->bool) (y :num))
                                  (n :num))) (y :num))))))))
                         (((miller_rabin_pseudoprime :num->num->bool)
                           (a :num)) (n :num)))) (a :num)))))))
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (a :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((<) :num->num->bool) (y :num))
                                   (n :num))) (y :num))))))))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num)))))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v' :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v' :num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (a :num))
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(y :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((<) :num->num->bool) (y :num))
                                  (n :num))) (y :num))))))))
                         (((((==) :num->num->(num->num->bool)->bool)
                            ((((EXP) :num->num->num) (a :num))
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num))) (t :num))))
                           ((((-) :num->num->num) (n :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((num_mod :num->num->num->bool) (n :num)))))
                       (a :num)))))))) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNION]),15,19,23,29,28,27,26,33,32,31,116;
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(num->bool)->(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (a :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((<) :num->num->bool) (y :num))
                                    (n :num))) (y :num))))))))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num)))))))
                   ((((UNION) :(num->bool)->(num->bool)->num->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (a :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(y :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((<) :num->num->bool) (y :num))
                                     (n :num))) (y :num))))))))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num)))))))
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (a :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((<) :num->num->bool) (y :num))
                                    (n :num))) (y :num))))))))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))))
                 ((FINITE :(num->bool)->bool)
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (a :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((<) :num->num->bool) (y :num))
                                    (n :num))) (y :num))))))))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (a :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((<) :num->num->bool) (y :num))
                                   (n :num))) (y :num))))))))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_RESTRICT; FINITE_NUMSEG_LT; FINITE_UNION]),15,19,23,29,28,27,26,33,32,31,117;
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(num->bool)->(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num)))))))
                   ((((UNION) :(num->bool)->(num->bool)->num->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num)))))))
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))))
                 ((FINITE :(num->bool)->bool)
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | x IN {y | P y} /\\ Q x}")]),15,19,23,29,28,27,26,33,32,31,118;
                (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                (CARD:(num->bool)->num)
                ({(a:num) | (a:num) < (n:num) /\
                            ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num))} UNION
                 {(a:num) | (a:num) < (n:num) /\
                            ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool) (n:num))}) [120]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),15,19,23,29,28,27,26,33,32,31,119;
                ((((==>) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((((UNION) :(num->bool)->(num->bool)->num->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v' :num).
                         (((?) :(num->bool)->bool)
                          (\(a :num).
                           ((((SETSPEC :num->bool->num->bool)
                              (v' :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (a :num))
                                (n :num)))
                              (((((==) :num->num->(num->num->bool)->bool)
                                 ((((EXP) :num->num->num) (a :num))
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num))) (t :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((num_mod :num->num->num->bool)
                                (n :num))))) (a :num)))))))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num))))
                               ((((-) :num->num->num) (n :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num)))))))))
                   ((((+) :num->num->num)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num))))))))
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((((-) :num->num->num) (n :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num))))))))))
                 ((((<=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num))))))))
                  ((((+) :num->num->num)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num))))))))
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))))) [121]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),15,19,23,29,28,27,26,33,32,31,120;
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v' :num).
                         (((?) :(num->bool)->bool)
                          (\(a :num).
                           ((((SETSPEC :num->bool->num->bool)
                              (v' :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (a :num))
                                (n :num)))
                              (((((==) :num->num->(num->num->bool)->bool)
                                 ((((EXP) :num->num->num) (a :num))
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num))) (t :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((num_mod :num->num->num->bool)
                                (n :num))))) (a :num))))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v' :num).
                          (((?) :(num->bool)->bool)
                           (\(a :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v' :num))
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (a :num))
                                 (n :num)))
                               (((((==) :num->num->(num->num->bool)->bool)
                                  ((((EXP) :num->num->num) (a :num))
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num)
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      (v :num))) (t :num))))
                                 ((((-) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((num_mod :num->num->num->bool)
                                 (n :num))))) (a :num))))))))
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((((INTER) :(num->bool)->(num->bool)->num->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v' :num).
                            (((?) :(num->bool)->bool)
                             (\(a :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v' :num))
                                ((((/\) :bool->bool->bool)
                                  ((((<) :num->num->bool) (a :num))
                                   (n :num)))
                                 (((((==) :num->num->(num->num->bool)->bool)
                                    ((((EXP) :num->num->num) (a :num))
                                     ((((*) :num->num->num)
                                       ((((EXP) :num->num->num)
                                         ((NUMERAL :num->num)
                                          ((BIT0 :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (v :num))) (t :num))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((num_mod :num->num->num->bool)
                                   (n :num))))) (a :num)))))))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v' :num).
                           (((?) :(num->bool)->bool)
                            (\(a :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v' :num))
                               ((((/\) :bool->bool->bool)
                                 ((((<) :num->num->bool) (a :num))
                                  (n :num)))
                                (((((==) :num->num->(num->num->bool)->bool)
                                   ((((EXP) :num->num->num) (a :num))
                                    ((((*) :num->num->num)
                                      ((((EXP) :num->num->num)
                                        ((NUMERAL :num->num)
                                         ((BIT0 :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       (v :num))) (t :num))))
                                  ((((-) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((num_mod :num->num->num->bool)
                                  (n :num))))) (a :num))))))))
                       (EMPTY :num->bool)))))
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((((UNION) :(num->bool)->(num->bool)->num->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v' :num).
                          (((?) :(num->bool)->bool)
                           (\(a :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v' :num))
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (a :num))
                                 (n :num)))
                               (((((==) :num->num->(num->num->bool)->bool)
                                  ((((EXP) :num->num->num) (a :num))
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num)
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      (v :num))) (t :num))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((num_mod :num->num->num->bool)
                                 (n :num))))) (a :num)))))))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v' :num).
                         (((?) :(num->bool)->bool)
                          (\(a :num).
                           ((((SETSPEC :num->bool->num->bool)
                              (v' :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (a :num))
                                (n :num)))
                              (((((==) :num->num->(num->num->bool)->bool)
                                 ((((EXP) :num->num->num) (a :num))
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num))) (t :num))))
                                ((((-) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((num_mod :num->num->num->bool)
                                (n :num))))) (a :num)))))))))
                    ((((+) :num->num->num)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v' :num).
                         (((?) :(num->bool)->bool)
                          (\(a :num).
                           ((((SETSPEC :num->bool->num->bool)
                              (v' :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (a :num))
                                (n :num)))
                              (((((==) :num->num->(num->num->bool)->bool)
                                 ((((EXP) :num->num->num) (a :num))
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num))) (t :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((num_mod :num->num->num->bool)
                                (n :num))))) (a :num))))))))
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num))))
                               ((((-) :num->num->num) (n :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num)))))))))))
                 ((((<=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num))))))))
                  ((((+) :num->num->num)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (a :num))
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num))) (t :num))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((num_mod :num->num->num->bool) (n :num)))))
                          (a :num))))))))
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((((-) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num)))))))))) [122]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,19,23,29,28,27,26,33,32,31,40,121;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) CARD_UNION)) rand) snd)),15,19,23,29,28,27,26,33,32,31,122;
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                         ((num_mod:num->num->num->bool) (n:num))} +
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                          (n:num) - 1)
                         ((num_mod:num->num->num->bool) (n:num))} [123]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),15,19,23,29,28,27,26,25,30;
              !(z:num).
                  (num_coprime:num#num->bool) ((n:num),(z:num))
                  ==> (CARD:(num->bool)->num)
                      {(a:num) | (a:num) < (n:num) /\
                                 ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                                  (z:num))
                                 ((num_mod:num->num->num->bool)
                                 (n:num))} <=
                      (nproduct:(num->bool)->(num->num)->num)
                      {(p:num) | (prime:num->bool) (p:num) /\
                                 (num_divides:num->num->bool) (p:num)
                                 (n:num)}
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [124]
              proof
                let z be num;
                (num_coprime:num#num->bool) ((n:num),(z:num))
                ==> (CARD:(num->bool)->num)
                    {(a:num) | (a:num) < (n:num) /\
                               ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                                (z:num))
                               ((num_mod:num->num->num->bool) (n:num))} <=
                    (nproduct:(num->bool)->(num->num)->num)
                    {(p:num) | (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)}
                    (\(p:num).
                         2 EXP (v:num) *
                         (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [125]
                proof
                  assume (num_coprime:num#num->bool) ((n:num),(z:num)) [126];
                  (n:num) = 2 EXP (s:num) * (t:num) + 1
                  ==> (num_coprime:num#num->bool) ((t:num),(n:num)) [127]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),15,19,23,29,28,27,26,25,126;
                  (~((n:num) = 0)
                   ==> (n:num) = 2 EXP (s:num) * (t:num) + 1)
                  ==> (num_coprime:num#num->bool) ((t:num),(n:num)) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,19,23,29,28,27,26,25,126,15,127;
                  (num_coprime:num#num->bool) ((t:num),(n:num)) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "st = n - 1 ==> ~(n = 0) ==> n = st + 1"))))),15,19,23,29,28,27,26,25,126,128;
                  (num_coprime:num#num->bool)
                  (2 EXP (v:num) * (t:num),(n:num)) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LMUL; COPRIME_LEXP; COPRIME_2]),15,19,23,29,28,27,26,25,126,129;
                  (FINITE:(num->bool)->bool)
                  {(p:num) | (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)} [131]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS]),15,19,23,29,28,27,26,25,126;
                  !(p:num) (s:num->bool).
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           (num_gcd:num#num->num)
                           (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) /\
                      ~((p:num) IN (s:num->bool)) /\
                      (FINITE:(num->bool)->bool) (s:num->bool)
                      ==> (num_gcd:num#num->num)
                          (2 EXP (v:num) * (t:num),(p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               (num_gcd:num#num->num)
                               (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                          (2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) *
                          (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) [132]
                  proof
                    let p be num;
                    let s be num->bool;
                    (FINITE:(num->bool)->bool) (s:num->bool)
                    ==> ~((p:num) IN (s:num->bool))
                    ==> (nproduct:(num->bool)->(num->num)->num)
                        (s:num->bool)
                        (\(p:num).
                             (num_gcd:num#num->num)
                             (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                        (nproduct:(num->bool)->(num->num)->num)
                        (s:num->bool)
                        (\(p:num).
                             2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1))
                    ==> (num_gcd:num#num->num)
                        (2 EXP (v:num) * (t:num),(p:num) - 1) *
                        (nproduct:(num->bool)->(num->num)->num)
                        (s:num->bool)
                        (\(p:num).
                             (num_gcd:num#num->num)
                             (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                        (2 EXP (v:num) *
                         (num_gcd:num#num->num) ((t:num),(p:num) - 1)) *
                        (nproduct:(num->bool)->(num->num)->num)
                        (s:num->bool)
                        (\(p:num).
                             2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [133]
                    proof
                      assume (FINITE:(num->bool)->bool) (s:num->bool) [134];
                      assume ~((p:num) IN (s:num->bool)) [135];
                      assume (nproduct:(num->bool)->(num->num)->num)
                             (s:num->bool)
                             (\(p:num).
                                  (num_gcd:num#num->num)
                                  (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                             (nproduct:(num->bool)->(num->num)->num)
                             (s:num->bool)
                             (\(p:num).
                                  2 EXP (v:num) *
                                  (num_gcd:num#num->num)
                                  ((t:num),(p:num) - 1)) [136];
                      2 EXP (v:num) *
                      (num_gcd:num#num->num) ((t:num),(p:num) - 1) =
                      0
                      ==> (num_gcd:num#num->num)
                          (2 EXP (v:num) * (t:num),(p:num) - 1) =
                          0 [137]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_EQ_0; GCD_ZERO; EXP_EQ_0; ARITH_EQ]),15,19,23,29,28,27,26,25,126,136,135,134;
                      (num_divides:num->num->bool)
                      ((num_gcd:num#num->num)
                      (2 EXP (v:num) * (t:num),(p:num) - 1))
                      (2 EXP (v:num) *
                       (num_gcd:num#num->num) ((t:num),(p:num) - 1)) /\
                      (2 EXP (v:num) *
                       (num_gcd:num#num->num) ((t:num),(p:num) - 1) =
                       0
                       ==> (num_gcd:num#num->num)
                           (2 EXP (v:num) * (t:num),(p:num) - 1) =
                           0) [138]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NUMBER_RULE (parse_term "gcd(a * b:num,c) divides a * gcd(b,c)")]),15,19,23,29,28,27,26,25,126,136,135,134,137;
                      (num_gcd:num#num->num)
                      (2 EXP (v:num) * (t:num),(p:num) - 1) <=
                      2 EXP (v:num) *
                      (num_gcd:num#num->num) ((t:num),(p:num) - 1) [139]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),15,19,23,29,28,27,26,25,126,136,135,134,138;
                      (num_gcd:num#num->num)
                      (2 EXP (v:num) * (t:num),(p:num) - 1) <=
                      2 EXP (v:num) *
                      (num_gcd:num#num->num) ((t:num),(p:num) - 1) /\
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           (num_gcd:num#num->num)
                           (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [140]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,19,23,29,28,27,26,25,126,136,135,134,139;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),15,19,23,29,28,27,26,25,126,136,135,134,140;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),15,19,23,29,28,27,26,25,126,133;
                  !(x:num) (s:num->bool).
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           (num_gcd:num#num->num)
                           (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                      (nproduct:(num->bool)->(num->num)->num)
                      (s:num->bool)
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) /\
                      ~((x:num) IN (s:num->bool)) /\
                      (FINITE:(num->bool)->bool) (s:num->bool)
                      ==> (num_gcd:num#num->num)
                          (2 EXP (v:num) * (t:num),(x:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               (num_gcd:num#num->num)
                               (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                          (2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(x:num) - 1)) *
                          (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) [141]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "s:num->bool"]),15,19,23,29,28,27,26,25,126,132;
                  (nproduct:(num->bool)->(num->num)->num) {}
                  (\(p:num).
                       (num_gcd:num#num->num)
                       (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                  (nproduct:(num->bool)->(num->num)->num) {}
                  (\(p:num).
                       2 EXP (v:num) *
                       (num_gcd:num#num->num) ((t:num),(p:num) - 1)) /\
                  (!(x:num) (s:num->bool).
                       (nproduct:(num->bool)->(num->num)->num)
                       (s:num->bool)
                       (\(p:num).
                            (num_gcd:num#num->num)
                            (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                       (nproduct:(num->bool)->(num->num)->num)
                       (s:num->bool)
                       (\(p:num).
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1)) /\
                       ~((x:num) IN (s:num->bool)) /\
                       (FINITE:(num->bool)->bool) (s:num->bool)
                       ==> (nproduct:(num->bool)->(num->num)->num)
                           ((x:num) INSERT (s:num->bool))
                           (\(p:num).
                                (num_gcd:num#num->num)
                                (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                           (nproduct:(num->bool)->(num->num)->num)
                           ((x:num) INSERT (s:num->bool))
                           (\(p:num).
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(p:num) - 1))) [142]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_CLAUSES; LE_REFL]),15,19,23,29,28,27,26,25,126,141;
                  !(s:num->bool).
                      (FINITE:(num->bool)->bool) (s:num->bool)
                      ==> (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               (num_gcd:num#num->num)
                               (2 EXP (v:num) * (t:num),(p:num) - 1)) <=
                          (nproduct:(num->bool)->(num->num)->num)
                          (s:num->bool)
                          (\(p:num).
                               2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) [143]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),15,19,23,29,28,27,26,25,126,142;
                  ((((==>) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num)))) (p :num))))))))
                  ((((<=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((prime :num->bool) (p :num)))
                            (((num_divides :num->num->bool) (p :num))
                             (n :num)))) (p :num)))))))
                    (\(p :num).
                     ((num_gcd :num#num->num)
                      ((((,) :num->num->num#num)
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         (t :num)))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))))
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((prime :num->bool) (p :num)))
                           (((num_divides :num->num->bool) (p :num))
                            (n :num)))) (p :num)))))))
                   (\(p :num).
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (v :num)))
                     ((num_gcd :num#num->num)
                      ((((,) :num->num->num#num) (t :num))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))))))) [144]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "{p | prime p /\\ p divides n}"), (parse_term "s:num->bool"))),15,19,23,29,28,27,26,25,126,143;
                  ((((<=) :num->num->bool)
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((num_gcd :num#num->num)
                       ((((,) :num->num->num#num)
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num))) (t :num)))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((prime :num->bool) (p :num)))
                            (((num_divides :num->num->bool) (p :num))
                             (n :num)))) (p :num)))))))
                    (\(p :num).
                     ((((*) :num->num->num)
                       ((((EXP) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (v :num)))
                      ((num_gcd :num#num->num)
                       ((((,) :num->num->num#num) (t :num))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))) [145]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | prime p /\\ p divides n}") MP_TAC),15,19,23,29,28,27,26,25,126,131,144;
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v' :num).
                         (((?) :(num->bool)->bool)
                          (\(a :num).
                           ((((SETSPEC :num->bool->num->bool)
                              (v' :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (a :num))
                                (n :num)))
                              (((((==) :num->num->(num->num->bool)->bool)
                                 ((((EXP) :num->num->num) (a :num))
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num))) (t :num)))) (z :num))
                               ((num_mod :num->num->num->bool)
                                (n :num))))) (a :num))))))))
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))
                      (\(p :num).
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num)
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (v :num))) (t :num)))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num)))) (z :num))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num))))))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))) [146]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LE_TRANS)),15,19,23,29,28,27,26,25,126,145;
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      ((num_coprime :num#num->bool)
                       ((((,) :num->num->num#num)
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num))) (t :num))) (n :num))))
                     ((((<=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v' :num).
                          (((?) :(num->bool)->bool)
                           (\(a :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v' :num))
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (a :num))
                                 (n :num)))
                               (((((==) :num->num->(num->num->bool)->bool)
                                  ((((EXP) :num->num->num) (a :num))
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num)
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      (v :num))) (t :num)))) (z :num))
                                ((num_mod :num->num->num->bool)
                                 (n :num))))) (a :num))))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((num_gcd :num#num->num)
                         ((((,) :num->num->num#num)
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (v :num))) (t :num)))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num)))) (z :num))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num))))))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))) [147]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,19,23,29,28,27,26,25,126,130,146;
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((ODD :num->bool) (n :num)))
                       ((((/\) :bool->bool->bool)
                         ((num_coprime :num#num->bool)
                          ((((,) :num->num->num#num)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (v :num))) (t :num))) (n :num))))
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (n :num)) (z :num))))))
                     ((((<=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v' :num).
                          (((?) :(num->bool)->bool)
                           (\(a :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v' :num))
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (a :num))
                                 (n :num)))
                               (((((==) :num->num->(num->num->bool)->bool)
                                  ((((EXP) :num->num->num) (a :num))
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num)
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      (v :num))) (t :num)))) (z :num))
                                ((num_mod :num->num->num->bool)
                                 (n :num))))) (a :num))))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((num_gcd :num#num->num)
                         ((((,) :num->num->num#num)
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (v :num))) (t :num)))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num)))) (z :num))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num))))))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))) [148]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,19,23,29,28,27,26,25,126,147;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) lhand rand)
              BOUND_POWER_RESIDUES_MODULO_ODD_COPRIME)) lhand) snd)),15,19,23,29,28,27,26,25,126,148;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),15,19,23,29,28,27,26,25,125;
              (num_coprime:num#num->bool) ((n:num),1) [149]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_MINUS1; COPRIME_1; COPRIME_SYM]),15,19,23,29,28,27,26,25;
              (num_coprime:num#num->bool) ((n:num),(n:num) - 1) [150]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_MINUS1; COPRIME_1; COPRIME_SYM]),15,19,23,29,28,27,26,25;
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(z :num).
                  ((((==>) :bool->bool->bool)
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (n :num)) (z :num))))
                   ((((<=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((((==) :num->num->(num->num->bool)->bool)
                                ((((EXP) :num->num->num) (a :num))
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num))) (t :num)))) (z :num))
                              ((num_mod :num->num->num->bool) (n :num)))))
                           (a :num))))))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num))))))))
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((prime :num->bool) (p :num)))
                           (((num_divides :num->num->bool) (p :num))
                            (n :num)))) (p :num)))))))
                   (\(p :num).
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (v :num)))
                     ((num_gcd :num#num->num)
                      ((((,) :num->num->num#num) (t :num))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))))))
                ((((<=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))
                 (((nproduct :(num->bool)->(num->num)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num)))) (p :num)))))))
                  (\(p :num).
                   ((((*) :num->num->num)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (v :num)))
                    ((num_gcd :num#num->num)
                     ((((,) :num->num->num#num) (t :num))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))))) [151]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (fun th -> then_ CONJ_TAC (MATCH_MP_TAC th))),15,19,23,29,28,27,26,25,149,150;
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))
                 (((nproduct :(num->bool)->(num->num)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num)))) (p :num)))))))
                  (\(p :num).
                   ((((*) :num->num->num)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (v :num)))
                    ((num_gcd :num#num->num)
                     ((((,) :num->num->num#num) (t :num))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))))
               ((((<=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v' :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v' :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (a :num)) (n :num)))
                         (((((==) :num->num->(num->num->bool)->bool)
                            ((((EXP) :num->num->num) (a :num))
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num))) (t :num))))
                           ((((-) :num->num->num) (n :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((num_mod :num->num->num->bool) (n :num)))))
                       (a :num))))))))
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (n :num)))) (p :num)))))))
                 (\(p :num).
                  ((((*) :num->num->num)
                    ((((EXP) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (v :num)))
                   ((num_gcd :num#num->num)
                    ((((,) :num->num->num#num) (t :num))
                     ((((-) :num->num->num) (p :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))))))) [152] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!z. coprime(n,z)\n          ==> CARD {a | a < n /\\ (a EXP (2 EXP v * t) == z) (mod n)} <=\n              nproduct {p | prime p /\\ p divides n}\n                       (\\p. 2 EXP v * gcd(t,p - 1))")
  MP_TAC),15,19,23,29,28,27,26,25,124,151;
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         ((a:num) EXP (2 EXP (v:num) * (t:num)) == 1)
                         ((num_mod:num->num->num->bool) (n:num))} +
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         ((a:num) EXP (2 EXP (v:num) * (t:num)) ==
                          (n:num) - 1)
                         ((num_mod:num->num->num->bool) (n:num))} <=
              2 *
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)}
              (\(p:num).
                   2 EXP (v:num) *
                   (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [153]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= b /\\ y <= b ==> x + y <= 2 * b"))),15,19,23,29,28,27,26,25,152;
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((miller_rabin_pseudoprime :num->num->bool)
                            (a :num)) (n :num)))) (a :num))))))))
                 ((((+) :num->num->num)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num))))))))
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num))))))))))
               ((((<=) :num->num->bool)
                 ((((+) :num->num->num)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v' :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v' :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((((==) :num->num->(num->num->bool)->bool)
                              ((((EXP) :num->num->num) (a :num))
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num))) (t :num))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((num_mod :num->num->num->bool) (n :num)))))
                         (a :num))))))))
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v' :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v' :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((((==) :num->num->(num->num->bool)->bool)
                             ((((EXP) :num->num->num) (a :num))
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num))) (t :num))))
                            ((((-) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((num_mod :num->num->num->bool) (n :num)))))
                        (a :num)))))))))
                ((((*) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((nproduct :(num->bool)->(num->num)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num)))) (p :num)))))))
                  (\(p :num).
                   ((((*) :num->num->num)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (v :num)))
                    ((num_gcd :num#num->num)
                     ((((,) :num->num->num#num) (t :num))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))))) [154]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,19,23,29,28,27,26,25,123,153;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS
  (parse_term
     "CARD {a | a < n /\\ (a EXP (2 EXP v * t) == 1) (mod n)} +\n    CARD {a | a < n /\\ (a EXP (2 EXP v * t) == n - 1) (mod n)}")),15,19,23,29,28,27,26,25,154;
            (ODD:num->bool) (n:num) /\
            ~(prime:num->bool) (n:num) /\
            2 EXP (s:num) * (t:num) = (n:num) - 1 /\
            (ODD:num->bool) (t:num) /\
            (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num) /\
                 ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                  ((p:num) - 1))
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                2 *
                (nproduct:(num->bool)->(num->num)->num)
                {(p:num) | (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num)}
                (\(p:num).
                     2 EXP (v:num) *
                     (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [155]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),15,19,23,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ODD]),15,19,23,155;
          (ODD:num->bool) (n:num) /\
          ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              2 *
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)}
              (\(p:num).
                   2 EXP (v:num) *
                   (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [156]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t = 0")),15,19,20,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH]),15,19,156;
        (ODD:num->bool) (n:num) /\
        ~(prime:num->bool) (n:num) /\
        2 EXP (s:num) * (t:num) = (n:num) - 1 /\
        (ODD:num->bool) (t:num) /\
        (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num) /\
             ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
              ((p:num) - 1))
        ==> (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            2 *
            (nproduct:(num->bool)->(num->num)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)}
            (\(p:num).
                 2 EXP (v:num) *
                 (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [157]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 2")),15,16,18;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ODD]),15,157;
      (ODD:num->bool) (n:num) /\
      ~(prime:num->bool) (n:num) /\
      2 EXP (s:num) * (t:num) = (n:num) - 1 /\
      (ODD:num->bool) (t:num) /\
      (?(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num) /\
           ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
            ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [158]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),12,14;
      (ODD:num->bool) (n:num)
      ==> ~(prime:num->bool) (n:num) /\
          2 EXP (s:num) * (t:num) = (n:num) - 1 /\
          (ODD:num->bool) (t:num) /\
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) /\
               ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                ((p:num) - 1))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          2 *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               2 EXP (v:num) *
               (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [159]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),158;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "ODD n")),11,159;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD)),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* At most 1/4 of coprime numbers are pseudoprime bases, except for n = 9.   *)
(* ------------------------------------------------------------------------- *)

let MILLER_RABIN_PSEUDOPRIME_BOUND_PHI = Miz3_inline.prove
 (`!n. ODD n /\ ~prime n /\ n > 9
       ==> CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= (phi n) DIV 4`,
  ("@binding:Examples/miller_rabin.ml:399:4:MILLER_RABIN_PSEUDOPRIME_BOUND_PHI:0", {miz|!(n:num).
    (ODD:num->bool) (n:num) /\
    ~(prime:num->bool) (n:num) /\
    (n:num) > 9
    ==> (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        (phi:num->num) (n:num) DIV 4 [1]
proof
  let n be num;
  ~((n:num) = 2)
  ==> ~((n:num) = 1)
  ==> ~((n:num) = 0)
  ==> (ODD:num->bool) (n:num) /\
      ~(prime:num->bool) (n:num) /\
      9 < (n:num)
  ==> (CARD:(num->bool)->num)
      {(a:num) | (a:num) < (n:num) /\
                 (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num)} <=
      (phi:num->num) (n:num) DIV 4 [2]
  proof
    assume ~((n:num) = 2) [3];
    assume ~((n:num) = 1) [4];
    assume ~((n:num) = 0) [5];
    9 < (n:num)
    ==> ~(prime:num->bool) (n:num)
    ==> (ODD:num->bool) (n:num)
    ==> (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        (phi:num->num) (n:num) DIV 4 [6]
    proof
      assume 9 < (n:num) [7];
      assume ~(prime:num->bool) (n:num) [8];
      assume (ODD:num->bool) (n:num) [9];
      !(s:num).
          (index:num->num->num) 2 ((n:num) - 1) = (s:num)
          ==> (?(m:num).
                   2 EXP (s:num) * (m:num) = (n:num) - 1 /\
                   ((n:num) - 1 = 0 \/
                    2 = 1 \/
                    ~(num_divides:num->num->bool) 2 (m:num)))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) DIV 4 [10]
      proof
        let s be num;
        assume (index:num->num->num) 2 ((n:num) - 1) = (s:num) [11];
        !(t:num).
            (ODD:num->bool) (t:num)
            ==> 2 EXP (s:num) * (t:num) = (n:num) - 1
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                (phi:num->num) (n:num) DIV 4 [12]
        proof
          let t be num;
          assume (ODD:num->bool) (t:num) [13];
          assume 2 EXP (s:num) * (t:num) = (n:num) - 1 [14];
          ?(x:num).
              !(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (num_divides:num->num->bool) (2 EXP (x:num))
                      ((p:num) - 1) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [EXP; DIVIDES_1]),5,4,3,9,8,7,11,14,13;
          !(p:num).
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (prime:num->bool) (p:num)
              ==> (?(M:num).
                       !(x:num).
                           (!(p:num).
                                (prime:num->bool) (p:num) /\
                                (num_divides:num->num->bool) (p:num)
                                (n:num)
                                ==> (num_divides:num->num->bool)
                                    (2 EXP (x:num))
                                    ((p:num) - 1))
                           ==> (x:num) <= (M:num)) [16]
          proof
            let p be num;
            assume (num_divides:num->num->bool) (p:num) (n:num) [17];
            assume (prime:num->bool) (p:num) [18];
            !(k:num).
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) (2 EXP (k:num))
                         ((p:num) - 1))
                ==> (k:num) <= (index:num->num->num) 2 ((p:num) - 1) [19]
            proof
              let k be num;
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> ((p:num) = 0 \/ (p:num) = 1) \/
                       (k:num) <= (index:num->num->num) 2 ((p:num) - 1))
              ==> (k:num) <= (index:num->num->num) 2 ((p:num) - 1) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0; PRIME_1]),5,4,3,9,8,7,11,14,13,18,17;
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (p:num) - 1 = 0 \/
                       2 = 1 \/
                       (k:num) <= (index:num->num->num) 2 ((p:num) - 1))
              ==> (k:num) <= (index:num->num->num) 2 ((p:num) - 1) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "n - 1 = 0 <=> n = 0 \\/ n = 1"); ARITH_EQ]),5,4,3,9,8,7,11,14,13,18,17,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),5,4,3,9,8,7,11,14,13,18,17,21;
            !(x:num).
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) (2 EXP (x:num))
                         ((p:num) - 1))
                ==> (x:num) <= (index:num->num->num) 2 ((p:num) - 1) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),5,4,3,9,8,7,11,14,13,18,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "index 2 (p - 1)")),5,4,3,9,8,7,11,14,13,18,17,22;
          (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num))
          ==> (?(M:num).
                   !(x:num).
                       (!(p:num).
                            (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool) (p:num)
                            (n:num)
                            ==> (num_divides:num->num->bool)
                                (2 EXP (x:num))
                                ((p:num) - 1))
                       ==> (x:num) <= (M:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),5,4,3,9,8,7,11,14,13,16;
          (~((n:num) = 1)
           ==> (?(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)))
          ==> (?(M:num).
                   !(x:num).
                       (!(p:num).
                            (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool) (p:num)
                            (n:num)
                            ==> (num_divides:num->num->bool)
                                (2 EXP (x:num))
                                ((p:num) - 1))
                       ==> (x:num) <= (M:num)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,7,11,14,13,23;
          ?(M:num).
              !(x:num).
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) (2 EXP (x:num))
                           ((p:num) - 1))
                  ==> (x:num) <= (M:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PRIME_FACTOR)),5,4,3,9,8,7,11,14,13,24;
          (?(x:num).
               !(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) (2 EXP (x:num))
                       ((p:num) - 1)) /\
          (?(M:num).
               !(x:num).
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)
                        ==> (num_divides:num->num->bool)
                            (2 EXP (x:num))
                            ((p:num) - 1))
                   ==> (x:num) <= (M:num)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,15,25;
          !(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (p:num) <= 1 \/ ~(EVEN:num->bool) (p:num) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_2; DIVIDES_TRANS; NOT_EVEN]),5,4,3,9,8,7,11,14,13;
          ((!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) (2 EXP 1)
                    ((p:num) - 1))
           ==> 1 <= 0)
          ==> (F:bool) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH; DIVIDES_2; EVEN_SUB]),5,4,3,9,8,7,11,14,13,27;
          ~(!(x:num).
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) (2 EXP (x:num))
                         ((p:num) - 1))
                ==> (x:num) <= 0) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),5,4,3,9,8,7,11,14,13,28;
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) (2 EXP 0) ((p:num) - 1)) /\
          (!(x:num).
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) (2 EXP (x:num))
                        ((p:num) - 1))
               ==> (x:num) <= 0)
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) DIV 4 [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~q ==> p /\\ q ==> r"))),5,4,3,9,8,7,11,14,13,29;
          (((!) :(num->bool)->bool)
           (\(v :num).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (n :num))))
                     (((num_divides :num->num->bool)
                       ((((EXP) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (v :num)))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num))))
                        (((num_divides :num->num->bool)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (x :num)))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))
                    ((((<=) :num->num->bool) (x :num)) (v :num)))))))
               ((((<=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (a :num)) (n :num)))
                         (((miller_rabin_pseudoprime :num->num->bool)
                           (a :num)) (n :num)))) (a :num))))))))
                ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (n :num))))
                    (((num_divides :num->num->bool)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((SUC :num->num) (v :num))))
                     ((((-) :num->num->num) (p :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))))))
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (n :num))))
                       (((num_divides :num->num->bool)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (x :num)))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))
                   ((((<=) :num->num->bool) (x :num))
                    ((SUC :num->num) (v :num))))))))
              ((((<=) :num->num->bool)
                ((CARD :(num->bool)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(a :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (a :num)) (n :num)))
                        (((miller_rabin_pseudoprime :num->num->bool)
                          (a :num)) (n :num)))) (a :num))))))))
               ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))) [31]
          proof
            let v be num;
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> (num_divides:num->num->bool) (2 EXP ((v:num) + 1))
                     ((p:num) - 1))
            ==> ((!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_divides:num->num->bool)
                          (2 EXP ((v:num) + 2))
                          ((p:num) - 1))
                 ==> (v:num) + 2 <= (v:num) + 1)
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                (phi:num->num) (n:num) DIV 4 [32]
            proof
              assume !(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool)
                             (2 EXP ((v:num) + 1))
                             ((p:num) - 1) [33];
              (?(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num) /\
                   ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                    ((p:num) - 1))
              ==> (CARD:(num->bool)->num)
                  {(a:num) | (a:num) < (n:num) /\
                             (miller_rabin_pseudoprime:num->num->bool)
                             (a:num)
                             (n:num)} <=
                  (phi:num->num) (n:num) DIV 4 [34]
              proof
                assume ?(p:num).
                           (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num) /\
                           ~(num_divides:num->num->bool)
                            (2 EXP ((v:num) + 2))
                            ((p:num) - 1) [35];
                (FINITE:(num->bool)->bool)
                {(p:num) | (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num)} [36]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS]),5,4,3,9,8,7,11,14,13,33,35;
                ((((==>) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num)))) (p :num))))))))
                 ((((<=) :num->num->bool)
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))))
                  ((phi :num->num) (n :num)))) [37]
                proof
                  assume (FINITE:(num->bool)->bool)
                         {(p:num) | (prime:num->bool) (p:num) /\
                                    (num_divides:num->num->bool)
                                    (p:num)
                                    (n:num)} [38];
                  ((((\/) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num))))))))
                     ((NUMERAL :num->num) (_0 :num))))
                   ((((\/) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))))
                    ((((\/) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num))))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))) [39]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,11,14,13,33,35,38;
                  ((((\/) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num))))))))
                     ((NUMERAL :num->num) (_0 :num))))
                   ((((\/) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))))
                    ((((\/) :bool->bool->bool)
                      ((((HAS_SIZE) :(num->bool)->num->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((HAS_SIZE) :(num->bool)->num->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))) [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),5,4,3,9,8,7,11,14,13,33,35,38,39;
                  (~((n:num) = 1)
                   ==> (?(p:num).
                            (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool) (p:num)
                            (n:num)))
                  ==> {(p:num) | (prime:num->bool) (p:num) /\
                                 (num_divides:num->num->bool) (p:num)
                                 (n:num)} =
                      {}
                  ==> 8 *
                      (nproduct:(num->bool)->(num->num)->num) {}
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                      (phi:num->num) (n:num) [41]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),5,4,3,9,8,7,11,14,13,33,35,38;
                  {(p:num) | (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)} =
                  {}
                  ==> 8 *
                      (nproduct:(num->bool)->(num->num)->num) {}
                      (\(p:num).
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                      (phi:num->num) (n:num) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PRIME_FACTOR)),5,4,3,9,8,7,11,14,13,33,35,38,41;
                  ((((==>) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num))))))))
                     ((NUMERAL :num->num) (_0 :num))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_EQ_0]),5,4,3,9,8,7,11,14,13,33,35,38,42;
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [44]
                  proof
                    assume 3 <=
                           (CARD:(num->bool)->num)
                           {(p:num) | (prime:num->bool) (p:num) /\
                                      (num_divides:num->num->bool)
                                      (p:num)
                                      (n:num)} [45];
                    !(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [46]
                    proof
                      let p be num;
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (prime:num->bool) (p:num)
                      ==> 2 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) *
                          ((p:num) - 1) [47]
                      proof
                        assume (num_divides:num->num->bool) (p:num)
                               (n:num) [48];
                        assume (prime:num->bool) (p:num) [49];
                        (p:num) = 0
                        ==> (?(m:num).
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1) *
                                 (m:num) =
                                 (p:num) - 1 /\
                                 (((p:num) = 0 \/ (p:num) = 1) \/
                                  ~(num_divides:num->num->bool) 2
                                   (m:num)))
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [50]
                        proof
                          assume (p:num) = 0 [51];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,51;
                        ~((p:num) = 0)
                        ==> (?(m:num).
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1) *
                                 (m:num) =
                                 (p:num) - 1 /\
                                 (((p:num) = 0 \/ (p:num) = 1) \/
                                  ~(num_divides:num->num->bool) 2
                                   (m:num)))
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [52]
                        proof
                          assume ~((p:num) = 0) [53];
                          (p:num) = 1
                          ==> (?(m:num).
                                   2 EXP
                                   (index:num->num->num) 2
                                   ((p:num) - 1) *
                                   (m:num) =
                                   (p:num) - 1 /\
                                   (((p:num) = 0 \/ (p:num) = 1) \/
                                    ~(num_divides:num->num->bool) 2
                                     (m:num)))
                          ==> 2 *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(p:num) - 1) <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) *
                              ((p:num) - 1) [54]
                          proof
                            assume (p:num) = 1 [55];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,55;
                          ~((p:num) = 1)
                          ==> (?(m:num).
                                   2 EXP
                                   (index:num->num->num) 2
                                   ((p:num) - 1) *
                                   (m:num) =
                                   (p:num) - 1 /\
                                   (((p:num) = 0 \/ (p:num) = 1) \/
                                    ~(num_divides:num->num->bool) 2
                                     (m:num)))
                          ==> 2 *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(p:num) - 1) <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) *
                              ((p:num) - 1) [56]
                          proof
                            assume ~((p:num) = 1) [57];
                            !(r:num).
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) =
                                (p:num) - 1 /\
                                (ODD:num->bool) (r:num)
                                ==> 2 *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(p:num) - 1) <=
                                    (p:num) EXP
                                    ((index:num->num->num) (p:num)
                                     (n:num) -
                                     1) *
                                    ((p:num) - 1) [58]
                            proof
                              let r be num;
                              (ODD:num->bool) (r:num)
                              ==> 2 EXP
                                  (index:num->num->num) 2 ((p:num) - 1) *
                                  (r:num) =
                                  (p:num) - 1
                              ==> 2 *
                                  2 EXP (v:num) *
                                  (num_gcd:num#num->num)
                                  ((t:num),(p:num) - 1) <=
                                  (p:num) EXP
                                  ((index:num->num->num) (p:num)
                                   (n:num) -
                                   1) *
                                  ((p:num) - 1) [59]
                              proof
                                assume (ODD:num->bool) (r:num) [60];
                                (p:num) - 1 = 0 \/ 2 = 1
                                ==> (v:num) + 1 = 0 [61]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60;
                                (r:num) = 0 ==> (t:num) = 0 [62]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60;
                                1 <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [63]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)"); ARITH_EQ; EXP_EQ_0]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60;
                                (r:num) = 0 \/
                                1 <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [64]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,63;
                                ((r:num) = 0 ==> (t:num) = 0) /\
                                ((r:num) = 0 \/
                                 1 <=
                                 (p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1)) [65]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,62,64;
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (r:num) /\
                                (r:num) * 1 <=
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [66]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GCD_LE; LE_MULT_LCANCEL]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,65;
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [67]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "g <= r /\\ r * 1 <= r * p ==> g <= r * p"))),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,66;
                                ((p:num) - 1 = 0 \/ 2 = 1
                                 ==> (v:num) + 1 = 0) /\
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [68]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,61,67;
                                (v:num) + 1 <=
                                (index:num->num->num) 2 ((p:num) - 1) /\
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [69]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_INDEX]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,68;
                                2 EXP (SUC:num->num) (v:num) <=
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) /\
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; LE_EXP; ARITH_EQ]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,69;
                                2 EXP (SUC:num->num) (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,70;
                                2 EXP (SUC:num->num) (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1) *
                                 (r:num)) *
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [72]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,71;
                                2 EXP (SUC:num->num) (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) *
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) [73]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,72;
                                2 EXP (SUC:num->num) (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                ((p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1) *
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1)) *
                                (r:num) [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,73;
                                2 *
                                2 EXP (v:num) *
                                1 *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) *
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) [75]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; MULT_ASSOC; GSYM (CONJUNCT2 EXP)]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,74;
                                2 *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1)) *
                                (num_gcd:num#num->num)
                                ((t:num),(r:num)) <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) *
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) [76]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GCD_ONE; COPRIME_REXP; COPRIME_2]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,75;
                                2 *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1) *
                                 (r:num)) <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) *
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (r:num) [77]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GCD_COPRIME_RMUL; COPRIME_LEXP; COPRIME_2]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,76;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,60,77;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,59;
                            !(m:num).
                                2 EXP
                                (index:num->num->num) 2 ((p:num) - 1) *
                                (m:num) =
                                (p:num) - 1 /\
                                (ODD:num->bool) (m:num)
                                ==> 2 *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(p:num) - 1) <=
                                    (p:num) EXP
                                    ((index:num->num->num) (p:num)
                                     (n:num) -
                                     1) *
                                    ((p:num) - 1) [78]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,58;
                            (?(m:num).
                                 2 EXP
                                 (index:num->num->num) 2 ((p:num) - 1) *
                                 (m:num) =
                                 (p:num) - 1 /\
                                 (((p:num) = 0 \/ (p:num) = 1) \/
                                  ~(num_divides:num->num->bool) 2
                                   (m:num)))
                            ==> 2 *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(p:num) - 1) <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) *
                                ((p:num) - 1) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_2; NOT_EVEN; LEFT_IMP_EXISTS_THM]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,78;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,57,79;
                          (?(m:num).
                               2 EXP
                               (index:num->num->num) 2 ((p:num) - 1) *
                               (m:num) =
                               (p:num) - 1 /\
                               (((p:num) = 0 \/ (p:num) = 1) \/
                                ~(num_divides:num->num->bool) 2 (m:num)))
                          ==> 2 *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(p:num) - 1) <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) *
                              ((p:num) - 1) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,54,56;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,53,80;
                        (?(m:num).
                             2 EXP
                             (index:num->num->num) 2 ((p:num) - 1) *
                             (m:num) =
                             (p:num) - 1 /\
                             (((p:num) = 0 \/ (p:num) = 1) \/
                              ~(num_divides:num->num->bool) 2 (m:num)))
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,50,52;
                        (?(m:num).
                             2 EXP
                             (index:num->num->num) 2 ((p:num) - 1) *
                             (m:num) =
                             (p:num) - 1 /\
                             ((p:num) - 1 = 0 \/
                              2 = 1 \/
                              ~(num_divides:num->num->bool) 2 (m:num)))
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "n - 1 = 0 <=> n = 0 \\/ n = 1"); ARITH_EQ]),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,81;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p - 1"; parse_term "2"] INDEX_DECOMPOSITION)),5,4,3,9,8,7,11,14,13,33,35,38,45,49,48,82;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,8,7,11,14,13,33,35,38,45,47;
                    !(x:num).
                        (prime:num->bool) (x:num) /\
                        (num_divides:num->num->bool) (x:num) (n:num)
                        ==> 2 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(x:num) - 1) <=
                            (x:num) EXP
                            ((index:num->num->num) (x:num) (n:num) - 1) *
                            ((x:num) - 1) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),5,4,3,9,8,7,11,14,13,33,35,38,45,46;
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num))))))))
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num))))))))
                        ((((<=) :num->num->bool)
                          ((\(x :num).
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (x :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))
                           (x :num)))
                         ((\(p :num).
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num) (p :num))
                              ((((-) :num->num->num)
                                (((index :num->num->num) (p :num))
                                 (n :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((-) :num->num->num) (p :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (x :num))))))) [84]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; LE_0; IN_ELIM_THM])),5,4,3,9,8,7,11,14,13,33,35,38,45,83;
                    ((((<=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(x :num).
                        ((((*) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num)))
                          ((num_gcd :num#num->num)
                           ((((,) :num->num->num#num) (t :num))
                            ((((-) :num->num->num) (x :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))
                      (\(p :num).
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num) (p :num))
                          ((((-) :num->num->num)
                            (((index :num->num->num) (p :num))
                             (n :num)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_LE),5,4,3,9,8,7,11,14,13,33,35,38,45,84;
                    ((((<=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(x :num).
                        ((((*) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num)))
                          ((num_gcd :num#num->num)
                           ((((,) :num->num->num#num) (t :num))
                            ((((-) :num->num->num) (x :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     ((((COND :bool->num->num->num)
                        ((((=) :num->num->bool) (n :num))
                         ((NUMERAL :num->num) (_0 :num))))
                       ((NUMERAL :num->num) (_0 :num)))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num) (p :num))
                           ((((-) :num->num->num)
                             (((index :num->num->num) (p :num))
                              (n :num)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))) [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,7,11,14,13,33,35,38,45,85;
                    (nproduct:(num->bool)->(num->num)->num)
                    {(p:num) | (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)}
                    (\(x:num).
                         2 *
                         2 EXP (v:num) *
                         (num_gcd:num#num->num) ((t:num),(x:num) - 1)) <=
                    (phi:num->num) (n:num) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [PHI_EXPAND]),5,4,3,9,8,7,11,14,13,33,35,38,45,86;
                    ((((<=) :num->num->bool)
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))))
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num)))))))
                        (\(p :num).
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num)))
                          ((num_gcd :num#num->num)
                           ((((,) :num->num->num#num) (t :num))
                            ((((-) :num->num->num) (p :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     ((phi :num->num) (n :num))) [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM NPRODUCT_CONST; FINITE_SPECIAL_DIVISORS; GSYM NPRODUCT_MUL]),5,4,3,9,8,7,11,14,13,33,35,38,45,87;
                    ((((/\) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((COND :bool->bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((NUMERAL :num->num) (_0 :num))))
                          ((((==>) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((NUMERAL :num->num) (_0 :num))))
                           ((((=) :num->num->bool)
                             ((CARD :(num->bool)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num))))))))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (T :bool)))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))
                          (\(p :num).
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (v :num)))
                            ((num_gcd :num#num->num)
                             ((((,) :num->num->num#num) (t :num))
                              ((((-) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((((<=) :num->num->bool)
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))))
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))
                         (\(p :num).
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (v :num)))
                           ((num_gcd :num#num->num)
                            ((((,) :num->num->num#num) (t :num))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))))))
                      ((phi :num->num) (n :num)))) [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),5,4,3,9,8,7,11,14,13,33,35,38,45,88;
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))
                          (\(p :num).
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (v :num)))
                            ((num_gcd :num#num->num)
                             ((((,) :num->num->num#num) (t :num))
                              ((((-) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))))
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))))
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))
                         (\(p :num).
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (v :num)))
                           ((num_gcd :num#num->num)
                            ((((,) :num->num->num#num) (t :num))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))
                     ((((<=) :num->num->bool)
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))))
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))
                         (\(p :num).
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (v :num)))
                           ((num_gcd :num#num->num)
                            ((((,) :num->num->num#num) (t :num))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))))))
                      ((phi :num->num) (n :num)))) [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL; LE_EXP]),5,4,3,9,8,7,11,14,13,33,35,38,45,89;
                    2 EXP 3 *
                    (nproduct:(num->bool)->(num->num)->num)
                    {(p:num) | (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)}
                    (\(p:num).
                         2 EXP (v:num) *
                         (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                    (phi:num->num) (n:num) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS
  (parse_term
     "2 EXP CARD {p | prime p /\\ p divides n} *\n      nproduct {p | prime p /\\ p divides n} (\\p. 2 EXP v * gcd(t,p - 1))")),5,4,3,9,8,7,11,14,13,33,35,38,45,90;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (ARITH_RULE (parse_term "8 = 2 EXP 3"))),5,4,3,9,8,7,11,14,13,33,35,38,45,91;
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         (p :num)) (EMPTY :num->bool))))
                     ((((<=) :num->num->bool)
                       ((((*) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))
                         (\(p :num).
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (v :num)))
                           ((num_gcd :num#num->num)
                            ((((,) :num->num->num#num) (t :num))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))))))
                      ((phi :num->num) (n :num)))))) [92]
                  proof
                    let p be num;
                    assume {(p:num) | (prime:num->bool) (p:num) /\
                                      (num_divides:num->num->bool)
                                      (p:num)
                                      (n:num)} =
                           {(p:num)} [93];
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (prime:num->bool) (p:num)
                    ==> 8 *
                        2 EXP (v:num) *
                        (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                        (p:num) EXP
                        ((index:num->num->num) (p:num) (n:num) - 1) *
                        ((p:num) - 1) [94]
                    proof
                      assume (num_divides:num->num->bool) (p:num)
                             (n:num) [95];
                      assume (prime:num->bool) (p:num) [96];
                      (p:num) = 0
                      ==> 8 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) *
                          ((p:num) - 1) [97]
                      proof
                        assume (p:num) = 0 [98];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,98;
                      ~((p:num) = 0)
                      ==> 8 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) *
                          ((p:num) - 1) [99]
                      proof
                        assume ~((p:num) = 0) [100];
                        (p:num) = 1
                        ==> 8 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [101]
                        proof
                          assume (p:num) = 1 [102];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,102;
                        ~((p:num) = 1)
                        ==> 8 *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [103]
                        proof
                          assume ~((p:num) = 1) [104];
                          (num_coprime:num#num->bool) (2,(t:num)) [105]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_2]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104;
                          (num_coprime:num#num->bool)
                          (2,
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [106]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "coprime(a,b) ==> coprime(a,gcd(b,c))"))),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,105;
                          (num_coprime:num#num->bool)
                          (2,
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) \/
                          (v:num) + 1 = 0 [107]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,106;
                          (num_divides:num->num->bool)
                          (2 EXP ((v:num) + 1))
                          ((p:num) - 1) /\
                          (num_divides:num->num->bool)
                          ((num_gcd:num#num->num)
                          ((t:num),(p:num) - 1))
                          ((p:num) - 1) /\
                          (num_coprime:num#num->bool)
                          (2 EXP ((v:num) + 1),
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) [108]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GCD; COPRIME_LEXP]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,107;
                          (num_divides:num->num->bool)
                          (2 EXP ((v:num) + 1) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1))
                          ((p:num) - 1) [109]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,108;
                          (num_divides:num->num->bool)
                          (2 EXP ((v:num) + 1) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1))
                          ((p:num) - 1) /\
                          ((p:num) - 1 = 0
                           ==> 2 EXP ((v:num) + 1) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1) =
                               0) [110]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,109;
                          2 EXP ((v:num) + 1) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) - 1 [111]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,110;
                          2 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) - 1 [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC; GSYM (CONJUNCT2 EXP); ADD1]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,111;
                          3 <= (p:num) [113]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_PRIME; NOT_ODD; DIVIDES_TRANS; DIVIDES_2]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104;
                          ~(3 = 1)
                          ==> ~(3 = 0)
                          ==> (num_divides:num->num->bool) 3 (n:num)
                          ==> (prime:num->bool) 3
                          ==> {(p:num) | (prime:num->bool) (p:num) /\
                                         (num_divides:num->num->bool)
                                         (p:num)
                                         (n:num)} =
                              {3}
                          ==> (n:num) =
                              3 EXP (index:num->num->num) 3 (n:num)
                          ==> 4 <=
                              3 EXP
                              ((index:num->num->num) 3 (n:num) - 1) [114]
                          proof
                            assume ~(3 = 1) [115];
                            assume ~(3 = 0) [116];
                            assume (num_divides:num->num->bool) 3
                                   (n:num) [117];
                            assume (prime:num->bool) 3 [118];
                            assume {(p:num) | (prime:num->bool) (p:num) /\
                                              (num_divides:num->num->bool)
                                              (p:num)
                                              (n:num)} =
                                   {3} [119];
                            2 <= 3 /\
                            2 < (index:num->num->num) 3 (n:num)
                            ==> 2 <=
                                (index:num->num->num) 3 (n:num) - 1 [120]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,11,14,13,33,35,38,119,118,117,116,115;
                            9 < (n:num) /\
                            (3 EXP 2 <
                             3 EXP (index:num->num->num) 3 (n:num)
                             ==> 3 EXP 2 <=
                                 3 EXP
                                 ((index:num->num->num) 3 (n:num) - 1)) [121]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_EXP; LE_EXP]),5,4,3,9,8,7,11,14,13,33,35,38,119,118,117,116,115,120;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "9 < n /\\ (3 EXP 2 < i ==> 3 EXP 2 <= j) ==> n = i ==> 4 <= j"))),5,4,3,9,8,7,11,14,13,33,35,38,119,118,117,116,115,121;
                          4 <= (p:num)
                          ==> (n:num) =
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num)
                          ==> 4 <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [122]
                          proof
                            assume 4 <= (p:num) [123];
                            ~((index:num->num->num) (p:num) (n:num) =
                              1)
                            ==> 4 <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [124]
                            proof
                              assume ~((index:num->num->num) (p:num)
                                       (n:num) =
                                       1) [125];
                              ~((index:num->num->num) (p:num) (n:num) =
                                0) [126]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INDEX_EQ_0]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125;
                              1 <=
                              (index:num->num->num) (p:num) (n:num) - 1 [127]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= n - 1 <=> ~(n = 0) /\\ ~(n = 1)")]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125,126;
                              4 EXP 1 <=
                              4 EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [128]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP; ARITH_EQ]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125,127;
                              4 <=
                              4 EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [129]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125,128;
                              4 <=
                              4 EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) /\
                              4 EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [130]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_MONO_LE]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125,129;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "4 EXP (index p n - 1)")),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,125,130;
                            (prime:num->bool) (n:num) =
                            (prime:num->bool)
                            ((p:num) EXP
                             (index:num->num->num) (p:num) (n:num))
                            ==> 4 <=
                                (p:num) EXP
                                ((index:num->num->num) (p:num) (n:num) -
                                 1) [131]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIME_EXP]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,124;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "prime")))),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,123,131;
                          (p:num) = 3 \/ 4 <= (p:num)
                          ==> (n:num) =
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num)
                          ==> 4 <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [132]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,114,122;
                          3 <= (p:num)
                          ==> (n:num) =
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num)
                          ==> 4 <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [133]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "3 <= p <=> p = 3 \\/ 4 <= p")]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,132;
                          (n:num) =
                          (p:num) EXP
                          (index:num->num->num) (p:num) (n:num)
                          ==> 4 <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [134]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "3 <= p") MP_TAC),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,113,133;
                          ((multiplicative:(num->num)->bool)
                           (\(n:num). (n:num)) /\
                           ~((n:num) = 0)
                           ==> (\(n:num). (n:num)) (n:num) =
                               (nproduct:(num->bool)->(num->num)->num)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                               (\(p:num).
                                    (\(n:num). (n:num))
                                    ((p:num) EXP
                                     (index:num->num->num) (p:num)
                                     (n:num))))
                          ==> 4 <=
                              (p:num) EXP
                              ((index:num->num->num) (p:num) (n:num) -
                               1) [135]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULTIPLICATIVE_ID; NPRODUCT_SING])),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,134;
                          4 <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) [136]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "\\n:num. n"; parse_term "n:num"] MULTIPLICATIVE_EXPAND)),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,135;
                          2 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) - 1 /\
                          4 <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) [137]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,112,136;
                          (2 *
                           2 EXP (v:num) *
                           (num_gcd:num#num->num) ((t:num),(p:num) - 1)) *
                          4 <=
                          ((p:num) - 1) *
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) [138]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,137;
                          8 *
                          2 EXP (v:num) *
                          (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                          (p:num) EXP
                          ((index:num->num->num) (p:num) (n:num) - 1) *
                          ((p:num) - 1) [139]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "8 * v * g <= p * q <=> (2 * v * g) * 4 <= q * p")]),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,138;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,104,139;
                        8 *
                        2 EXP (v:num) *
                        (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                        (p:num) EXP
                        ((index:num->num->num) (p:num) (n:num) - 1) *
                        ((p:num) - 1) [140]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,101,103;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,100,140;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,4,3,9,8,7,11,14,13,33,35,38,93,96,95,97,99;
                    8 *
                    2 EXP (v:num) *
                    (num_gcd:num#num->num) ((t:num),(p:num) - 1) <=
                    (p:num) EXP
                    ((index:num->num->num) (p:num) (n:num) - 1) *
                    ((p:num) - 1) [141]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) STRIP_ASSUME_TAC
     (MATCH_MP
        (SET_RULE (parse_term "{x | P x /\\ Q x} = {p} ==> P p /\\ Q p"))))),5,4,3,9,8,7,11,14,13,33,35,38,93,94;
                    ((((<=) :num->num->bool)
                      ((((*) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num)))))))
                        (\(p :num).
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (v :num)))
                          ((num_gcd :num#num->num)
                           ((((,) :num->num->num#num) (t :num))
                            ((((-) :num->num->num) (p :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     ((((COND :bool->num->num->num)
                        ((((=) :num->num->bool) (n :num))
                         ((NUMERAL :num->num) (_0 :num))))
                       ((NUMERAL :num->num) (_0 :num)))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num) (p :num))
                           ((((-) :num->num->num)
                             (((index :num->num->num) (p :num))
                              (n :num)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))) [142]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NPRODUCT_SING]),5,4,3,9,8,7,11,14,13,33,35,38,93,141;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [PHI_EXPAND]),5,4,3,9,8,7,11,14,13,33,35,38,93,142;
                  ((((==>) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         (a :num)) (EMPTY :num->bool))))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [143]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "p:num"))),5,4,3,9,8,7,11,14,13,33,35,38,92;
                  ((((==>) :bool->bool->bool)
                    ((((HAS_SIZE) :(num->bool)->num->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [144]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),5,4,3,9,8,7,11,14,13,33,35,38,143;
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    (((!) :(num->bool)->bool)
                     (\(a' :num).
                      ((((==>) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool) (a :num))
                              (a' :num))))
                           ((((=) :(num->bool)->(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (a :num))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a' :num)) (EMPTY :num->bool))))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num)))
                               ((num_gcd :num#num->num)
                                ((((,) :num->num->num#num) (t :num))
                                 ((((-) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))
                          ((phi :num->num) (n :num)))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (a' :num))
                             (a :num))))
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (a' :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (a :num)) (EMPTY :num->bool))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))))) [145]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),5,4,3,9,8,7,11,14,13,33,35,38;
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    (((!) :(num->bool)->bool)
                     (\(q :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((index :num->num->num) (p :num)) (n :num))))
                         (((num_divides :num->num->bool)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((((+) :num->num->num) (v :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (p :num)) (q :num))))
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (p :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (q :num)) (EMPTY :num->bool))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))))) [146]
                  proof
                    let p q be num;
                    ((((==>) :bool->bool->bool)
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         (p :num))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          (q :num)) (EMPTY :num->bool)))))
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (p :num)) (q :num))))
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((index :num->num->num) (p :num)) (n :num))))
                         (((num_divides :num->num->bool)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((((+) :num->num->num) (v :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((<=) :num->num->bool)
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           (\(p :num).
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (v :num)))
                             ((num_gcd :num#num->num)
                              ((((,) :num->num->num#num) (t :num))
                               ((((-) :num->num->num) (p :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))))
                        ((phi :num->num) (n :num)))))) [147]
                    proof
                      assume {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)} =
                             {(p:num), (q:num)} [148];
                      assume ~((p:num) = (q:num)) [149];
                      assume 2 <= (index:num->num->num) (p:num) (n:num) \/
                             (num_divides:num->num->bool)
                             (2 EXP ((v:num) + 2))
                             ((p:num) - 1) [150];
                      ~((q:num) = 1)
                      ==> ~((q:num) = 0)
                      ==> ~((p:num) = 1)
                      ==> ~((p:num) = 0)
                      ==> (num_divides:num->num->bool) (q:num) (n:num)
                      ==> (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (prime:num->bool) (q:num)
                      ==> (prime:num->bool) (p:num)
                      ==> 8 *
                          (nproduct:(num->bool)->(num->num)->num)
                          {(p:num) | (prime:num->bool) (p:num) /\
                                     (num_divides:num->num->bool)
                                     (p:num)
                                     (n:num)}
                          (\(p:num).
                               2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) <=
                          (phi:num->num) (n:num) [151]
                      proof
                        assume ~((q:num) = 1) [152];
                        assume ~((q:num) = 0) [153];
                        assume ~((p:num) = 1) [154];
                        assume ~((p:num) = 0) [155];
                        assume (num_divides:num->num->bool) (q:num)
                               (n:num) [156];
                        assume (num_divides:num->num->bool) (p:num)
                               (n:num) [157];
                        assume (prime:num->bool) (q:num) [158];
                        assume (prime:num->bool) (p:num) [159];
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (q:num) EXP
                        (index:num->num->num) (q:num) (n:num) =
                        (n:num)
                        ==> 8 *
                            (2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [160]
                        proof
                          assume (p:num) EXP
                                 (index:num->num->num) (p:num) (n:num) *
                                 (q:num) EXP
                                 (index:num->num->num) (q:num) (n:num) =
                                 (n:num) [161];
                          2 <= (index:num->num->num) (p:num) (n:num)
                          ==> 8 *
                              (2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(q:num) - 1) <=
                              ((p:num) EXP
                               ((index:num->num->num) (p:num) (n:num) -
                                1) *
                               ((p:num) - 1)) *
                              (q:num) EXP
                              ((index:num->num->num) (q:num) (n:num) -
                               1) *
                              ((q:num) - 1) [162]
                          proof
                            assume 2 <=
                                   (index:num->num->num) (p:num)
                                   (n:num) [163];
                            1 <=
                            (index:num->num->num) (p:num) (n:num) - 1 [164]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "2 <= n ==> 1 <= n - 1")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163;
                            2 EXP 1 <=
                            2 EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) [165]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP; ARITH_EQ]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,164;
                            2 <=
                            2 EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) [166]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,165;
                            2 <=
                            2 EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) /\
                            2 EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) [167]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP_MONO_LE; PRIME_GE_2]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,166;
                            2 <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) [168]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "2 EXP (index p n - 1)")),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,167;
                            (num_coprime:num#num->bool) (2,(t:num)) [169]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_2]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [170]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "coprime(a,b) ==> coprime(a,gcd(b,c))"))),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,169;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) \/
                            (v:num) + 1 = 0 [171]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,170;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1))
                            ((p:num) - 1) /\
                            (num_divides:num->num->bool)
                            ((num_gcd:num#num->num)
                            ((t:num),(p:num) - 1))
                            ((p:num) - 1) /\
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [172]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GCD; COPRIME_LEXP]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,171;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1))
                            ((p:num) - 1) [173]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,172;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1))
                            ((p:num) - 1) /\
                            ((p:num) - 1 = 0
                             ==> 2 EXP ((v:num) + 1) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1) =
                                 0) [174]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_EQ_0;
  EXP_EQ_0;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,173;
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) - 1 [175]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,174;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [176]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "coprime(a,b) ==> coprime(a,gcd(b,c))"))),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,169;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) \/
                            (v:num) + 1 = 0 [177]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,176;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1))
                            ((q:num) - 1) /\
                            (num_divides:num->num->bool)
                            ((num_gcd:num#num->num)
                            ((t:num),(q:num) - 1))
                            ((q:num) - 1) /\
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [178]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GCD; COPRIME_LEXP]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,177;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1))
                            ((q:num) - 1) [179]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,178;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) [180]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LMUL),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,179;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) /\
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1) =
                             0
                             ==> 2 EXP ((v:num) + 1) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(q:num) - 1) =
                                 0) [181]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_EQ_0;
  EXP_EQ_0;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,180;
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [182]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,181;
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) - 1 /\
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [183]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,175,182;
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) - 1) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [184]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,183;
                            2 <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) /\
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) - 1) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [185]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,168,184;
                            2 *
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [186]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,185;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM (CONJUNCT2 EXP);
  ADD1;
  ARITH_RULE
    (parse_term
       "8 * (e1 * g1) * (e2 * g2) <= (p * p') * (q * q') <=>\n          2 * ((2 * e1) * g1) * ((2 * e2) * g2) <= p * p' * q * q'")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,163,186;
                          (num_divides:num->num->bool)
                          (2 EXP ((v:num) + 2))
                          ((p:num) - 1)
                          ==> 8 *
                              (2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(q:num) - 1) <=
                              ((p:num) EXP
                               ((index:num->num->num) (p:num) (n:num) -
                                1) *
                               ((p:num) - 1)) *
                              (q:num) EXP
                              ((index:num->num->num) (q:num) (n:num) -
                               1) *
                              ((q:num) - 1) [187]
                          proof
                            assume (num_divides:num->num->bool)
                                   (2 EXP ((v:num) + 2))
                                   ((p:num) - 1) [188];
                            (num_coprime:num#num->bool) (2,(t:num)) [189]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_2]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [190]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "coprime(a,b) ==> coprime(a,gcd(b,c))"))),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,189;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) \/
                            (v:num) + 2 = 0 [191]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,190;
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 2),
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [192]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_LEXP]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,191;
                            (num_divides:num->num->bool)
                            (2 EXP (((v:num) + 1) + 1))
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) /\
                            (num_coprime:num#num->bool)
                            (2 EXP (((v:num) + 1) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [193]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "(v + 1) + 1 = v + 2"); DIVIDES_LMUL]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,192;
                            (num_divides:num->num->bool)
                            (2 EXP (((v:num) + 1) + 1))
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) /\
                            (num_divides:num->num->bool)
                            ((num_gcd:num#num->num)
                            ((t:num),(p:num) - 1))
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) /\
                            (num_coprime:num#num->bool)
                            (2 EXP (((v:num) + 1) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) [194]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "gcd(a,b) divides c * b")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,193;
                            (num_divides:num->num->bool)
                            (2 EXP (((v:num) + 1) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1))
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) [195]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,194;
                            (num_divides:num->num->bool)
                            (2 EXP (((v:num) + 1) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1))
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) /\
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1) =
                             0
                             ==> 2 EXP (((v:num) + 1) + 1) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1) =
                                 0) [196]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_EQ_0;
  EXP_EQ_0;
  COPRIME_LEXP;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,195;
                            2 EXP (((v:num) + 1) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) [197]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,196;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [198]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "coprime(a,b) ==> coprime(a,gcd(b,c))"))),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,189;
                            (num_coprime:num#num->bool)
                            (2,
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) \/
                            (v:num) + 1 = 0 [199]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,198;
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [200]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_LEXP]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,199;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) /\
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [201]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "(v + 1) + 1 = v + 2"); DIVIDES_LMUL]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,200;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) /\
                            (num_divides:num->num->bool)
                            ((num_gcd:num#num->num)
                            ((t:num),(q:num) - 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) /\
                            (num_coprime:num#num->bool)
                            (2 EXP ((v:num) + 1),
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1)) [202]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "gcd(a,b) divides c * b")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,201;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) [203]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,202;
                            (num_divides:num->num->bool)
                            (2 EXP ((v:num) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(q:num) - 1))
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1)) /\
                            ((q:num) EXP
                             ((index:num->num->num) (q:num) (n:num) -
                              1) *
                             ((q:num) - 1) =
                             0
                             ==> 2 EXP ((v:num) + 1) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(q:num) - 1) =
                                 0) [204]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_EQ_0;
  EXP_EQ_0;
  COPRIME_LEXP;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,203;
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [205]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,204;
                            2 EXP (((v:num) + 1) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(p:num) - 1) <=
                            (p:num) EXP
                            ((index:num->num->num) (p:num) (n:num) - 1) *
                            ((p:num) - 1) /\
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [206]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,197,205;
                            (2 EXP (((v:num) + 1) + 1) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP ((v:num) + 1) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [207]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,206;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM (CONJUNCT2 EXP);
  ADD1;
  ARITH_RULE
    (parse_term
       "8 * (e1 * g1) * (e2 * g2) <= (p * p') * (q * q') <=>\n           ((2 * 2 * e1) * g1) * ((2 * e2) * g2) <= (p * p') * (q * q')")]),5,4,3,9,8,7,11,14,13,33,35,38,149,148,159,158,157,156,155,154,153,152,161,188,207;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,161,162,187;
                        (n:num) =
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (q:num) EXP
                        (index:num->num->num) (q:num) (n:num)
                        ==> 8 *
                            (2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [208]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,160;
                        (n:num) =
                        (nproduct:(num->bool)->(num->num)->num)
                        {(p:num), (q:num)}
                        (\(p:num).
                             (p:num) EXP
                             (index:num->num->num) (p:num) (n:num))
                        ==> 8 *
                            (nproduct:(num->bool)->(num->num)->num)
                            {(p:num), (q:num)}
                            (\(p:num).
                                 2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) <=
                            (nproduct:(num->bool)->(num->num)->num)
                            {(p:num), (q:num)}
                            (\(p:num).
                                 (p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1) *
                                 ((p:num) - 1)) [209]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_EMPTY;
  IN_INSERT;
  NOT_IN_EMPTY;
  MULT_CLAUSES]),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,208;
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((multiplicative :(num->num)->bool)
                               (\(n :num). (n :num))))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (n :num))
                               ((NUMERAL :num->num) (_0 :num))))))
                           ((((=) :num->num->bool)
                             ((\(n :num). (n :num)) (n :num)))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((\(n :num). (n :num))
                               ((((EXP) :num->num->num) (p :num))
                                (((index :num->num->num) (p :num))
                                 (n :num)))))))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num)))
                               ((num_gcd :num#num->num)
                                ((((,) :num->num->num#num) (t :num))
                                 ((((-) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))
                          ((((COND :bool->num->num->num)
                             ((((=) :num->num->bool) (n :num))
                              ((NUMERAL :num->num) (_0 :num))))
                            ((NUMERAL :num->num) (_0 :num)))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((((-) :num->num->num)
                                  (((index :num->num->num) (p :num))
                                   (n :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((-) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))) [210]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULTIPLICATIVE_ID])),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,209;
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((((COND :bool->num->num->num)
                            ((((=) :num->num->bool) (n :num))
                             ((NUMERAL :num->num) (_0 :num))))
                           ((NUMERAL :num->num) (_0 :num)))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           (\(p :num).
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((((-) :num->num->num)
                                 (((index :num->num->num) (p :num))
                                  (n :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))) [211]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "\\n:num. n"; parse_term "n:num"] MULTIPLICATIVE_EXPAND)),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,210;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [PHI_EXPAND]),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,159,158,157,156,155,154,153,152,211;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_
  (then_
     (thenl_
        (SUBGOAL_THEN
           (parse_term "prime p /\\ prime q /\\ p divides n /\\ q divides n")
           STRIP_ASSUME_TAC) [ASM SET_TAC []; ALL_TAC])
     (SUBGOAL_THEN
        (parse_term "~(p = 0) /\\ ~(p = 1) /\\ ~(q = 0) /\\ ~(q = 1)")
        STRIP_ASSUME_TAC)) [ASM_MESON_TAC [PRIME_0; PRIME_1]; ALL_TAC]),5,4,3,9,8,7,11,14,13,33,35,38,150,149,148,151;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),5,4,3,9,8,7,11,14,13,33,35,38,147;
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    (((!) :(num->bool)->bool)
                     (\(a' :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((index :num->num->num) (a :num)) (n :num))))
                         (((num_divides :num->num->bool)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((((+) :num->num->num) (v :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((-) :num->num->num) (a :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (a :num))
                             (a' :num))))
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (a :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (a' :num)) (EMPTY :num->bool))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))))) [212]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "q:num"]),5,4,3,9,8,7,11,14,13,33,35,38,146;
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    (((!) :(num->bool)->bool)
                     (\(q :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((index :num->num->num) (p :num))
                               (n :num))))
                            (((num_divides :num->num->bool)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((((+) :num->num->num) (v :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         (((~) :bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((index :num->num->num) (q :num))
                              (n :num))))
                           (((num_divides :num->num->bool)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((((+) :num->num->num) (v :num))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((-) :num->num->num) (q :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (p :num)) (q :num))))
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (p :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (q :num)) (EMPTY :num->bool))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))))) [213]
                  proof
                    let p q be num;
                    ((((==>) :bool->bool->bool)
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         (p :num))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          (q :num)) (EMPTY :num->bool)))))
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (p :num)) (q :num))))
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((\/) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (((index :num->num->num) (q :num))
                             (n :num))))
                          (((num_divides :num->num->bool)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((((+) :num->num->num) (v :num))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((((-) :num->num->num) (q :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((index :num->num->num) (p :num))
                              (n :num))))
                           (((num_divides :num->num->bool)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((((+) :num->num->num) (v :num))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((-) :num->num->num) (p :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))) [214]
                    proof
                      assume {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)} =
                             {(p:num), (q:num)} [215];
                      assume ~((p:num) = (q:num)) [216];
                      assume ~(2 <=
                               (index:num->num->num) (q:num) (n:num) \/
                               (num_divides:num->num->bool)
                               (2 EXP ((v:num) + 2))
                               ((q:num) - 1)) [217];
                      assume ~(2 <=
                               (index:num->num->num) (p:num) (n:num) \/
                               (num_divides:num->num->bool)
                               (2 EXP ((v:num) + 2))
                               ((p:num) - 1)) [218];
                      ~((q:num) = 1)
                      ==> ~((q:num) = 0)
                      ==> ~((p:num) = 1)
                      ==> ~((p:num) = 0)
                      ==> (num_divides:num->num->bool) (q:num) (n:num)
                      ==> (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (prime:num->bool) (q:num)
                      ==> (prime:num->bool) (p:num)
                      ==> 8 *
                          (nproduct:(num->bool)->(num->num)->num)
                          {(p:num) | (prime:num->bool) (p:num) /\
                                     (num_divides:num->num->bool)
                                     (p:num)
                                     (n:num)}
                          (\(p:num).
                               2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) <=
                          (phi:num->num) (n:num) [219]
                      proof
                        assume ~((q:num) = 1) [220];
                        assume ~((q:num) = 0) [221];
                        assume ~((p:num) = 1) [222];
                        assume ~((p:num) = 0) [223];
                        assume (num_divides:num->num->bool) (q:num)
                               (n:num) [224];
                        assume (num_divides:num->num->bool) (p:num)
                               (n:num) [225];
                        assume (prime:num->bool) (q:num) [226];
                        assume (prime:num->bool) (p:num) [227];
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (q:num) EXP
                        (index:num->num->num) (q:num) (n:num) =
                        (n:num)
                        ==> 8 *
                            (2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [228]
                        proof
                          assume (p:num) EXP
                                 (index:num->num->num) (p:num) (n:num) *
                                 (q:num) EXP
                                 (index:num->num->num) (q:num) (n:num) =
                                 (n:num) [229];
                          ~(num_divides:num->num->bool)
                           (2 EXP ((v:num) + 2))
                           ((q:num) - 1)
                          ==> ~(2 <=
                                (index:num->num->num) (q:num) (n:num))
                          ==> ~(num_divides:num->num->bool)
                               (2 EXP ((v:num) + 2))
                               ((p:num) - 1)
                          ==> ~(2 <=
                                (index:num->num->num) (p:num) (n:num))
                          ==> 8 *
                              (2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(q:num) - 1) <=
                              ((p:num) EXP
                               ((index:num->num->num) (p:num) (n:num) -
                                1) *
                               ((p:num) - 1)) *
                              (q:num) EXP
                              ((index:num->num->num) (q:num) (n:num) -
                               1) *
                              ((q:num) - 1) [230]
                          proof
                            assume ~(num_divides:num->num->bool)
                                    (2 EXP ((v:num) + 2))
                                    ((q:num) - 1) [231];
                            assume ~(2 <=
                                     (index:num->num->num) (q:num)
                                     (n:num)) [232];
                            assume ~(num_divides:num->num->bool)
                                    (2 EXP ((v:num) + 2))
                                    ((p:num) - 1) [233];
                            assume ~(2 <=
                                     (index:num->num->num) (p:num)
                                     (n:num)) [234];
                            ~(num_divides:num->num->bool)
                             (2 EXP ((v:num) + 2))
                             ((q:num) - 1)
                            ==> ~(num_divides:num->num->bool)
                                 (2 EXP ((v:num) + 2))
                                 ((p:num) - 1)
                            ==> (p:num) EXP 1 * (q:num) EXP 1 = (n:num)
                            ==> 8 *
                                (2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(q:num) - 1) <=
                                ((p:num) EXP (1 - 1) * ((p:num) - 1)) *
                                (q:num) EXP (1 - 1) *
                                ((q:num) - 1) [235]
                            proof
                              assume ~(num_divides:num->num->bool)
                                      (2 EXP ((v:num) + 2))
                                      ((q:num) - 1) [236];
                              assume ~(num_divides:num->num->bool)
                                      (2 EXP ((v:num) + 2))
                                      ((p:num) - 1) [237];
                              assume (p:num) EXP 1 * (q:num) EXP 1 =
                                     (n:num) [238];
                              ~(num_divides:num->num->bool)
                               (2 EXP ((v:num) + 2))
                               ((q:num) - 1)
                              ==> ~(num_divides:num->num->bool)
                                   (2 EXP ((v:num) + 2))
                                   ((p:num) - 1)
                              ==> (p:num) * (q:num) = (n:num)
                              ==> 8 *
                                  (2 EXP (v:num) *
                                   (num_gcd:num#num->num)
                                   ((t:num),(p:num) - 1)) *
                                  2 EXP (v:num) *
                                  (num_gcd:num#num->num)
                                  ((t:num),(q:num) - 1) <=
                                  ((p:num) EXP (1 - 1) * ((p:num) - 1)) *
                                  (q:num) EXP (1 - 1) *
                                  ((q:num) - 1) [239]
                              proof
                                assume ~(num_divides:num->num->bool)
                                        (2 EXP ((v:num) + 2))
                                        ((q:num) - 1) [240];
                                assume ~(num_divides:num->num->bool)
                                        (2 EXP ((v:num) + 2))
                                        ((p:num) - 1) [241];
                                assume (p:num) * (q:num) = (n:num) [242];
                                ((num_divides:num->num->bool)
                                 (2 EXP ((v:num) + 1))
                                 ((p:num) - 1) /\
                                 ~(num_divides:num->num->bool)
                                  (2 EXP (((v:num) + 1) + 1))
                                  ((p:num) - 1)) /\
                                (num_divides:num->num->bool)
                                (2 EXP ((v:num) + 1))
                                ((q:num) - 1) /\
                                ~(num_divides:num->num->bool)
                                 (2 EXP (((v:num) + 1) + 1))
                                 ((q:num) - 1) [243]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "(n + 1) + 1 = n + 2")]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240;
                                (index:num->num->num) 2 ((p:num) - 1) =
                                (v:num) + 1 /\
                                (index:num->num->num) 2 ((q:num) - 1) =
                                (v:num) + 1 [244]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [INDEX_UNIQUE_ALT;
  ARITH_EQ;
  ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,243;
                                !(a:num).
                                    2 EXP ((v:num) + 1) * (a:num) =
                                    (p:num) - 1 /\
                                    (ODD:num->bool) (a:num)
                                    ==> (!(m:num).
                                             2 EXP ((v:num) + 1) *
                                             (m:num) =
                                             (q:num) - 1 /\
                                             (ODD:num->bool) (m:num)
                                             ==> 8 *
                                                 (2 EXP (v:num) *
                                                  (num_gcd:num#num->num)
                                                  ((t:num),(p:num) - 1)) *
                                                 2 EXP (v:num) *
                                                 (num_gcd:num#num->num)
                                                 ((t:num),(q:num) - 1) <=
                                                 ((p:num) - 1) *
                                                 ((q:num) - 1)) [245]
                                proof
                                  let a be num;
                                  (ODD:num->bool) (a:num)
                                  ==> (p:num) - 1 =
                                      2 EXP ((v:num) + 1) * (a:num)
                                  ==> (!(m:num).
                                           2 EXP ((v:num) + 1) *
                                           (m:num) =
                                           (q:num) - 1 /\
                                           (ODD:num->bool) (m:num)
                                           ==> 8 *
                                               (2 EXP (v:num) *
                                                (num_gcd:num#num->num)
                                                ((t:num),(p:num) - 1)) *
                                               2 EXP (v:num) *
                                               (num_gcd:num#num->num)
                                               ((t:num),(q:num) - 1) <=
                                               ((p:num) - 1) *
                                               ((q:num) - 1)) [246]
                                  proof
                                    assume (ODD:num->bool) (a:num) [247];
                                    assume (p:num) - 1 =
                                           2 EXP ((v:num) + 1) *
                                           (a:num) [248];
                                    !(b:num).
                                        2 EXP ((v:num) + 1) * (b:num) =
                                        (q:num) - 1 /\
                                        (ODD:num->bool) (b:num)
                                        ==> 8 *
                                            (2 EXP (v:num) *
                                             (num_gcd:num#num->num)
                                             ((t:num),(p:num) - 1)) *
                                            2 EXP (v:num) *
                                            (num_gcd:num#num->num)
                                            ((t:num),(q:num) - 1) <=
                                            ((p:num) - 1) *
                                            ((q:num) - 1) [249]
                                    proof
                                      let b be num;
                                      (ODD:num->bool) (b:num)
                                      ==> (q:num) - 1 =
                                          2 EXP ((v:num) + 1) * (b:num)
                                      ==> 8 *
                                          (2 EXP (v:num) *
                                           (num_gcd:num#num->num)
                                           ((t:num),(p:num) - 1)) *
                                          2 EXP (v:num) *
                                          (num_gcd:num#num->num)
                                          ((t:num),(q:num) - 1) <=
                                          ((p:num) - 1) * ((q:num) - 1) [250]
                                      proof
                                        assume (ODD:num->bool) (b:num) [251];
                                        assume (q:num) - 1 =
                                               2 EXP ((v:num) + 1) *
                                               (b:num) [252];
                                        (num_divides:num->num->bool)
                                        (b:num)
                                        (t:num)
                                        ==> (num_divides:num->num->bool)
                                            (a:num)
                                            (t:num)
                                        ==> (F:bool) [253]
                                        proof
                                          assume (num_divides:num->num->bool)
                                                 (b:num)
                                                 (t:num) [254];
                                          assume (num_divides:num->num->bool)
                                                 (a:num)
                                                 (t:num) [255];
                                          (num_divides:num->num->bool)
                                          (a:num)
                                          (t:num) /\
                                          (num_divides:num->num->bool)
                                          (b:num)
                                          (t:num) /\
                                          (num_coprime:num#num->bool)
                                          ((a:num),2 EXP ((v:num) + 1)) /\
                                          (num_coprime:num#num->bool)
                                          ((b:num),2 EXP ((v:num) + 1)) [256]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_REXP; COPRIME_2]),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254;
                                          2 EXP (s:num) * (t:num) + 1 =
                                          (2 EXP ((v:num) + 1) *
                                           (a:num) +
                                           1) *
                                          (2 EXP ((v:num) + 1) *
                                           (b:num) +
                                           1)
                                          ==> 2 EXP ((v:num) + 1) *
                                              (a:num) =
                                              2 EXP ((v:num) + 1) *
                                              (b:num) [257]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "a divides t /\\ b divides t /\\ coprime(a,v) /\\ coprime(b,v)\n        ==> s * t + 1 = (v * a + 1) * (v * b + 1)\n            ==> v * a = v * b"))),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254,256;
                                          2 EXP (s:num) * (t:num) + 1 =
                                          (2 EXP ((v:num) + 1) *
                                           (a:num) +
                                           1) *
                                          (2 EXP ((v:num) + 1) *
                                           (b:num) +
                                           1)
                                          ==> 2 EXP ((v:num) + 1) *
                                              (a:num) +
                                              1 =
                                              2 EXP ((v:num) + 1) *
                                              (b:num) +
                                              1 [258]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_RCANCEL]),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254,257;
                                          2 EXP ((v:num) + 1) * (a:num) +
                                          1 =
                                          (p:num)
                                          ==> 2 EXP ((v:num) + 1) *
                                              (b:num) +
                                              1 =
                                              (q:num)
                                          ==> 2 EXP (s:num) * (t:num) +
                                              1 =
                                              (p:num) * (q:num)
                                          ==> (p:num) = (q:num) [259]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (DISCH_THEN ((o) SUBST1_TAC SYM))),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254,258;
                                          2 EXP ((v:num) + 1) * (a:num) +
                                          1 =
                                          (p:num)
                                          ==> 2 EXP ((v:num) + 1) *
                                              (b:num) +
                                              1 =
                                              (q:num)
                                          ==> 2 EXP (s:num) * (t:num) +
                                              1 =
                                              (n:num)
                                          ==> (p:num) = (q:num) [260]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254,259;
                                          (~((p:num) = 0)
                                           ==> 2 EXP ((v:num) + 1) *
                                               (a:num) +
                                               1 =
                                               (p:num))
                                          ==> (~((q:num) = 0)
                                               ==> 2 EXP ((v:num) + 1) *
                                                   (b:num) +
                                                   1 =
                                                   (q:num))
                                          ==> (~((n:num) = 0)
                                               ==> 2 EXP (s:num) *
                                                   (t:num) +
                                                   1 =
                                                   (n:num))
                                          ==> ~((p:num) = (q:num))
                                          ==> (F:bool) [261]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,247,251,255,254,260;
                                          (~((n:num) = 0)
                                           ==> 2 EXP (s:num) * (t:num) +
                                               1 =
                                               (n:num))
                                          ==> ~((p:num) = (q:num))
                                          ==> (F:bool) [262]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC
        (MATCH_MP
           (ARITH_RULE (parse_term "n - 1 = m ==> ~(n = 0) ==> m + 1 = n")))))),5,4,3,9,8,7,11,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,255,254,261;
                                          ~((p:num) = (q:num))
                                          ==> (F:bool) [263]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "m = n - 1 ==> ~(n = 0) ==> m + 1 = n"))))),5,4,3,9,8,7,11,14,13,33,35,38,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,255,254,262;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p:num = q)")),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,255,254,263;
                                        ~((num_divides:num->num->bool)
                                          (a:num)
                                          (t:num) /\
                                          (num_divides:num->num->bool)
                                          (b:num)
                                          (t:num)) [264]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,253;
                                        ~((num_gcd:num#num->num)
                                          ((t:num),(a:num)) =
                                          (a:num) /\
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) =
                                          (b:num)) [265]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM DIVIDES_GCD_RIGHT]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,264;
                                        ~((num_gcd:num#num->num)
                                          ((t:num),(b:num)) =
                                          (b:num))
                                        ==> (num_gcd:num#num->num)
                                            ((t:num),(a:num)) *
                                            2 *
                                            (num_gcd:num#num->num)
                                            ((t:num),(b:num)) <=
                                            (a:num) * (b:num) [266]
                                        proof
                                          assume ~((num_gcd:num#num->num)
                                                   ((t:num),(b:num)) =
                                                   (b:num)) [267];
                                          ~((b:num) = 0) /\
                                          ~((num_gcd:num#num->num)
                                            ((t:num),(b:num)) =
                                            (b:num)) [268]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267;
                                          (num_divides:num->num->bool)
                                          ((num_gcd:num#num->num)
                                          ((t:num),(b:num)))
                                          (b:num) /\
                                          ~((b:num) = 0) /\
                                          ~((num_gcd:num#num->num)
                                            ((t:num),(b:num)) =
                                            (b:num)) [269]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GCD]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267,268;
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) <=
                                          (b:num) [270]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROPERLY_DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267,269;
                                          ((a:num) = 0 ==> (t:num) = 0) /\
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) <=
                                          (b:num) [271]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM_MESON_TAC [ODD]; ALL_TAC]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267,270;
                                          (num_gcd:num#num->num)
                                          ((t:num),(a:num)) <=
                                          (a:num) /\
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) <=
                                          (b:num) [272]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GCD_LE]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267,271;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,267,272;
                                        ~((num_gcd:num#num->num)
                                          ((t:num),(a:num)) =
                                          (a:num))
                                        ==> (num_gcd:num#num->num)
                                            ((t:num),(b:num)) *
                                            2 *
                                            (num_gcd:num#num->num)
                                            ((t:num),(a:num)) <=
                                            (b:num) * (a:num) [273]
                                        proof
                                          assume ~((num_gcd:num#num->num)
                                                   ((t:num),(a:num)) =
                                                   (a:num)) [274];
                                          ~((a:num) = 0) /\
                                          ~((num_gcd:num#num->num)
                                            ((t:num),(a:num)) =
                                            (a:num)) [275]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274;
                                          (num_divides:num->num->bool)
                                          ((num_gcd:num#num->num)
                                          ((t:num),(a:num)))
                                          (a:num) /\
                                          ~((a:num) = 0) /\
                                          ~((num_gcd:num#num->num)
                                            ((t:num),(a:num)) =
                                            (a:num)) [276]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GCD]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274,275;
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(a:num)) <=
                                          (a:num) [277]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROPERLY_DIVIDES_LE_IMP),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274,276;
                                          ((b:num) = 0 ==> (t:num) = 0) /\
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(a:num)) <=
                                          (a:num) [278]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM_MESON_TAC [ODD]; ALL_TAC]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274,277;
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) <=
                                          (b:num) /\
                                          2 *
                                          (num_gcd:num#num->num)
                                          ((t:num),(a:num)) <=
                                          (a:num) [279]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GCD_LE]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274,278;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,274,279;
                                        (~((num_gcd:num#num->num)
                                           ((t:num),(b:num)) =
                                           (b:num))
                                         ==> (num_gcd:num#num->num)
                                             ((t:num),(a:num)) *
                                             2 *
                                             (num_gcd:num#num->num)
                                             ((t:num),(b:num)) <=
                                             (a:num) * (b:num)) /\
                                        (~((num_gcd:num#num->num)
                                           ((t:num),(a:num)) =
                                           (a:num))
                                         ==> (num_gcd:num#num->num)
                                             ((t:num),(b:num)) *
                                             2 *
                                             (num_gcd:num#num->num)
                                             ((t:num),(a:num)) <=
                                             (b:num) * (a:num)) [280]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,266,273;
                                        ~((num_gcd:num#num->num)
                                          ((t:num),(a:num)) =
                                          (a:num) /\
                                          (num_gcd:num#num->num)
                                          ((t:num),(b:num)) =
                                          (b:num)) /\
                                        (~((num_gcd:num#num->num)
                                           ((t:num),(b:num)) =
                                           (b:num))
                                         ==> (num_gcd:num#num->num)
                                             ((t:num),(a:num)) *
                                             2 *
                                             (num_gcd:num#num->num)
                                             ((t:num),(b:num)) <=
                                             (a:num) * (b:num)) /\
                                        (~((num_gcd:num#num->num)
                                           ((t:num),(a:num)) =
                                           (a:num))
                                         ==> (num_gcd:num#num->num)
                                             ((t:num),(b:num)) *
                                             2 *
                                             (num_gcd:num#num->num)
                                             ((t:num),(a:num)) <=
                                             (b:num) * (a:num)) [281]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,265,280;
                                        2 *
                                        (num_gcd:num#num->num)
                                        ((t:num),(a:num)) *
                                        (num_gcd:num#num->num)
                                        ((t:num),(b:num)) <=
                                        (a:num) * (b:num) [282]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "~(a' = a /\\ b' = b) /\\\n        (~(b' = b) ==> a' * (2 * b') <= a * b) /\\\n        (~(a' = a) ==> b' * (2 * a') <= b * a)\n        ==> 2 * a' * b' <= a * b"))),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,281;
                                        2 EXP (v:num) * 2 EXP (v:num) =
                                        0 \/
                                        2 *
                                        (num_gcd:num#num->num)
                                        ((t:num),(a:num)) *
                                        (num_gcd:num#num->num)
                                        ((t:num),(b:num)) <=
                                        (a:num) * (b:num) [283]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,282;
                                        (2 EXP (v:num) * 2 EXP (v:num)) *
                                        2 *
                                        (num_gcd:num#num->num)
                                        ((t:num),(a:num)) *
                                        (num_gcd:num#num->num)
                                        ((t:num),(b:num)) <=
                                        (2 EXP (v:num) * 2 EXP (v:num)) *
                                        (a:num) *
                                        (b:num) [284]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,283;
                                        8 *
                                        (2 EXP (v:num) *
                                         (num_gcd:num#num->num)
                                         ((t:num),(a:num))) *
                                        2 EXP (v:num) *
                                        (num_gcd:num#num->num)
                                        ((t:num),(b:num)) <=
                                        (2 EXP ((v:num) + 1) * (a:num)) *
                                        2 EXP ((v:num) + 1) *
                                        (b:num) [285]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXP_ADD;
  EXP_1;
  ARITH_RULE
    (parse_term
       "8 * (v * g1) * (v * g2) <= ((v * 2) * a) * (v * 2) * b <=>\n        (v * v) * 2 * g1 * g2 <= (v * v) * a * b")]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,284;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COPRIME_REXP;
  COPRIME_2;
  NUMBER_RULE (parse_term "coprime(a,b) ==> gcd(a,b * c) = gcd(a,c)")]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,252,251,285;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,250;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:num")),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,248,247,249;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,246;
                                !(m:num).
                                    2 EXP ((v:num) + 1) * (m:num) =
                                    (p:num) - 1 /\
                                    (ODD:num->bool) (m:num)
                                    ==> (!(m:num).
                                             2 EXP ((v:num) + 1) *
                                             (m:num) =
                                             (q:num) - 1 /\
                                             (ODD:num->bool) (m:num)
                                             ==> 8 *
                                                 (2 EXP (v:num) *
                                                  (num_gcd:num#num->num)
                                                  ((t:num),(p:num) - 1)) *
                                                 2 EXP (v:num) *
                                                 (num_gcd:num#num->num)
                                                 ((t:num),(q:num) - 1) <=
                                                 ((p:num) - 1) *
                                                 ((q:num) - 1)) [286]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,245;
                                (?(m:num).
                                     2 EXP ((v:num) + 1) * (m:num) =
                                     (p:num) - 1 /\
                                     (2 = 1 \/
                                      ~(num_divides:num->num->bool) 2
                                       (m:num)))
                                ==> (?(m:num).
                                         2 EXP ((v:num) + 1) * (m:num) =
                                         (q:num) - 1 /\
                                         (2 = 1 \/
                                          ~(num_divides:num->num->bool)
                                           2
                                           (m:num)))
                                ==> 8 *
                                    (2 EXP (v:num) *
                                     (num_gcd:num#num->num)
                                     ((t:num),(p:num) - 1)) *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(q:num) - 1) <=
                                    ((p:num) - 1) * ((q:num) - 1) [287]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ; LEFT_IMP_EXISTS_THM; DIVIDES_2; NOT_EVEN]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,286;
                                (?(m:num).
                                     2 EXP ((v:num) + 1) * (m:num) =
                                     (p:num) - 1 /\
                                     ((p:num) - 1 = 0 \/
                                      2 = 1 \/
                                      ~(num_divides:num->num->bool) 2
                                       (m:num)))
                                ==> (?(m:num).
                                         2 EXP ((v:num) + 1) * (m:num) =
                                         (q:num) - 1 /\
                                         ((q:num) - 1 = 0 \/
                                          2 = 1 \/
                                          ~(num_divides:num->num->bool)
                                           2
                                           (m:num)))
                                ==> 8 *
                                    (2 EXP (v:num) *
                                     (num_gcd:num#num->num)
                                     ((t:num),(p:num) - 1)) *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(q:num) - 1) <=
                                    ((p:num) - 1) * ((q:num) - 1) [288]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "p - 1 = 0 <=> p = 0 \\/ p = 1")]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,287;
                                (?(m:num).
                                     2 EXP
                                     (index:num->num->num) 2
                                     ((p:num) - 1) *
                                     (m:num) =
                                     (p:num) - 1 /\
                                     ((p:num) - 1 = 0 \/
                                      2 = 1 \/
                                      ~(num_divides:num->num->bool) 2
                                       (m:num)))
                                ==> (?(m:num).
                                         2 EXP
                                         (index:num->num->num) 2
                                         ((q:num) - 1) *
                                         (m:num) =
                                         (q:num) - 1 /\
                                         ((q:num) - 1 = 0 \/
                                          2 = 1 \/
                                          ~(num_divides:num->num->bool)
                                           2
                                           (m:num)))
                                ==> 8 *
                                    (2 EXP (v:num) *
                                     (num_gcd:num#num->num)
                                     ((t:num),(p:num) - 1)) *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(q:num) - 1) <=
                                    ((p:num) - 1) * ((q:num) - 1) [289]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "index 2 (p - 1) = v + 1 /\\ index 2 (q - 1) = v + 1")
  (CONJUNCTS_THEN SUBST1_TAC)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,244,288;
                                (?(m:num).
                                     2 EXP
                                     (index:num->num->num) 2
                                     ((q:num) - 1) *
                                     (m:num) =
                                     (q:num) - 1 /\
                                     ((q:num) - 1 = 0 \/
                                      2 = 1 \/
                                      ~(num_divides:num->num->bool) 2
                                       (m:num)))
                                ==> 8 *
                                    (2 EXP (v:num) *
                                     (num_gcd:num#num->num)
                                     ((t:num),(p:num) - 1)) *
                                    2 EXP (v:num) *
                                    (num_gcd:num#num->num)
                                    ((t:num),(q:num) - 1) <=
                                    ((p:num) - 1) * ((q:num) - 1) [290]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p - 1"; parse_term "2"] INDEX_DECOMPOSITION)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,289;
                                8 *
                                (2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(q:num) - 1) <=
                                ((p:num) - 1) * ((q:num) - 1) [291]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "q - 1"; parse_term "2"] INDEX_DECOMPOSITION)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,290;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUB_REFL; EXP; MULT_CLAUSES]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,242,241,240,291;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXP_1])),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,238,237,236,239;
                            (index:num->num->num) (p:num) (n:num) = 1
                            ==> (index:num->num->num) (q:num) (n:num) =
                                1
                            ==> 8 *
                                (2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(q:num) - 1) <=
                                ((p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1) *
                                 ((p:num) - 1)) *
                                (q:num) EXP
                                ((index:num->num->num) (q:num) (n:num) -
                                 1) *
                                ((q:num) - 1) [292]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN SUBST_ALL_TAC)),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,229,233,231,235;
                            (index:num->num->num) (p:num) (n:num) = 0 \/
                            (index:num->num->num) (p:num) (n:num) = 1
                            ==> (index:num->num->num) (q:num) (n:num) =
                                0 \/
                                (index:num->num->num) (q:num) (n:num) =
                                1
                            ==> 8 *
                                (2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) *
                                2 EXP (v:num) *
                                (num_gcd:num#num->num)
                                ((t:num),(q:num) - 1) <=
                                ((p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1) *
                                 ((p:num) - 1)) *
                                (q:num) EXP
                                ((index:num->num->num) (q:num) (n:num) -
                                 1) *
                                ((q:num) - 1) [293]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INDEX_EQ_0]),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,229,233,231,292;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC
        (MATCH_MP (ARITH_RULE (parse_term "~(2 <= n) ==> n = 0 \\/ n = 1")))))),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,229,234,233,232,231,293;
                          ~(2 <= (index:num->num->num) (p:num) (n:num)) /\
                          ~(num_divides:num->num->bool)
                           (2 EXP ((v:num) + 2))
                           ((p:num) - 1)
                          ==> ~(2 <=
                                (index:num->num->num) (q:num) (n:num)) /\
                              ~(num_divides:num->num->bool)
                               (2 EXP ((v:num) + 2))
                               ((q:num) - 1)
                          ==> 8 *
                              (2 EXP (v:num) *
                               (num_gcd:num#num->num)
                               ((t:num),(p:num) - 1)) *
                              2 EXP (v:num) *
                              (num_gcd:num#num->num)
                              ((t:num),(q:num) - 1) <=
                              ((p:num) EXP
                               ((index:num->num->num) (p:num) (n:num) -
                                1) *
                               ((p:num) - 1)) *
                              (q:num) EXP
                              ((index:num->num->num) (q:num) (n:num) -
                               1) *
                              ((q:num) - 1) [294]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,9,8,7,11,14,13,33,35,38,216,215,227,226,225,224,223,222,221,220,229,230;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [DE_MORGAN_THM])))),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,229,294;
                        (n:num) =
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (q:num) EXP
                        (index:num->num->num) (q:num) (n:num)
                        ==> 8 *
                            (2 EXP (v:num) *
                             (num_gcd:num#num->num)
                             ((t:num),(p:num) - 1)) *
                            2 EXP (v:num) *
                            (num_gcd:num#num->num)
                            ((t:num),(q:num) - 1) <=
                            ((p:num) EXP
                             ((index:num->num->num) (p:num) (n:num) -
                              1) *
                             ((p:num) - 1)) *
                            (q:num) EXP
                            ((index:num->num->num) (q:num) (n:num) - 1) *
                            ((q:num) - 1) [295]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,228;
                        (n:num) =
                        (nproduct:(num->bool)->(num->num)->num)
                        {(p:num), (q:num)}
                        (\(p:num).
                             (p:num) EXP
                             (index:num->num->num) (p:num) (n:num))
                        ==> 8 *
                            (nproduct:(num->bool)->(num->num)->num)
                            {(p:num), (q:num)}
                            (\(p:num).
                                 2 EXP (v:num) *
                                 (num_gcd:num#num->num)
                                 ((t:num),(p:num) - 1)) <=
                            (nproduct:(num->bool)->(num->num)->num)
                            {(p:num), (q:num)}
                            (\(p:num).
                                 (p:num) EXP
                                 ((index:num->num->num) (p:num) (n:num) -
                                  1) *
                                 ((p:num) - 1)) [296]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_EMPTY;
  IN_INSERT;
  NOT_IN_EMPTY;
  MULT_CLAUSES]),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,295;
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((multiplicative :(num->num)->bool)
                               (\(n :num). (n :num))))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (n :num))
                               ((NUMERAL :num->num) (_0 :num))))))
                           ((((=) :num->num->bool)
                             ((\(n :num). (n :num)) (n :num)))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((\(n :num). (n :num))
                               ((((EXP) :num->num->num) (p :num))
                                (((index :num->num->num) (p :num))
                                 (n :num)))))))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num)))
                               ((num_gcd :num#num->num)
                                ((((,) :num->num->num#num) (t :num))
                                 ((((-) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))
                          ((((COND :bool->num->num->num)
                             ((((=) :num->num->bool) (n :num))
                              ((NUMERAL :num->num) (_0 :num))))
                            ((NUMERAL :num->num) (_0 :num)))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((((-) :num->num->num)
                                  (((index :num->num->num) (p :num))
                                   (n :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((-) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))) [297]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULTIPLICATIVE_ID])),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,296;
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((((COND :bool->num->num->num)
                            ((((=) :num->num->bool) (n :num))
                             ((NUMERAL :num->num) (_0 :num))))
                           ((NUMERAL :num->num) (_0 :num)))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           (\(p :num).
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((((-) :num->num->num)
                                 (((index :num->num->num) (p :num))
                                  (n :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))) [298]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "\\n:num. n"; parse_term "n:num"] MULTIPLICATIVE_EXPAND)),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,297;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [PHI_EXPAND]),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,227,226,225,224,223,222,221,220,298;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_
  (then_
     (thenl_
        (SUBGOAL_THEN
           (parse_term "prime p /\\ prime q /\\ p divides n /\\ q divides n")
           STRIP_ASSUME_TAC) [ASM SET_TAC []; ALL_TAC])
     (SUBGOAL_THEN
        (parse_term "~(p = 0) /\\ ~(p = 1) /\\ ~(q = 0) /\\ ~(q = 1)")
        STRIP_ASSUME_TAC)) [ASM_MESON_TAC [PRIME_0; PRIME_1]; ALL_TAC]),5,4,3,9,8,7,11,14,13,33,35,38,218,217,216,215,219;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),5,4,3,9,8,7,11,14,13,33,35,38,214;
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    (((!) :(num->bool)->bool)
                     (\(a' :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((index :num->num->num) (a :num))
                               (n :num))))
                            (((num_divides :num->num->bool)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((((+) :num->num->num) (v :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((-) :num->num->num) (a :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         (((~) :bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((index :num->num->num) (a' :num))
                              (n :num))))
                           (((num_divides :num->num->bool)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((((+) :num->num->num) (v :num))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((-) :num->num->num) (a' :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (a :num))
                             (a' :num))))
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (a :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (a' :num)) (EMPTY :num->bool))))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            (\(p :num).
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (v :num)))
                              ((num_gcd :num#num->num)
                               ((((,) :num->num->num#num) (t :num))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))))
                         ((phi :num->num) (n :num))))))))) [299]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "q:num"]),5,4,3,9,8,7,11,14,13,33,35,38,213;
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      (((!) :(num->bool)->bool)
                       (\(a' :num).
                        ((((==>) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((index :num->num->num) (a :num))
                              (n :num))))
                           (((num_divides :num->num->bool)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((((+) :num->num->num) (v :num))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((-) :num->num->num) (a :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (a :num))
                               (a' :num))))
                            ((((=) :(num->bool)->(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a :num))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a' :num)) (EMPTY :num->bool))))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              (\(p :num).
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num)))
                                ((num_gcd :num#num->num)
                                 ((((,) :num->num->num#num) (t :num))
                                  ((((-) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           ((phi :num->num) (n :num))))))))))
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(a' :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((\/) :bool->bool->bool)
                              ((((<=) :num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((index :num->num->num) (a :num))
                                (n :num))))
                             (((num_divides :num->num->bool)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((((+) :num->num->num) (v :num))
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((-) :num->num->num) (a :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          (((~) :bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((index :num->num->num) (a' :num))
                               (n :num))))
                            (((num_divides :num->num->bool)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((((+) :num->num->num) (v :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((-) :num->num->num) (a' :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))))
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool) (a :num))
                              (a' :num))))
                           ((((=) :(num->bool)->(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((prime :num->bool) (p :num)))
                                    (((num_divides :num->num->bool)
                                      (p :num)) (n :num)))) (p :num)))))))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (a :num))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a' :num)) (EMPTY :num->bool))))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             (\(p :num).
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (v :num)))
                               ((num_gcd :num#num->num)
                                ((((,) :num->num->num#num) (t :num))
                                 ((((-) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))
                          ((phi :num->num) (n :num)))))))))) [300]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,212,299;
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      (((!) :(num->bool)->bool)
                       (\(a' :num).
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (a :num))
                                (a' :num))))
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a' :num)) (EMPTY :num->bool))))))
                           ((((<=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num)))
                                 ((num_gcd :num#num->num)
                                  ((((,) :num->num->num#num) (t :num))
                                   ((((-) :num->num->num) (p :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))))))
                            ((phi :num->num) (n :num)))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (a' :num))
                               (a :num))))
                            ((((=) :(num->bool)->(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a' :num))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num)) (EMPTY :num->bool))))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              (\(p :num).
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num)))
                                ((num_gcd :num#num->num)
                                 ((((,) :num->num->num#num) (t :num))
                                  ((((-) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           ((phi :num->num) (n :num))))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(a' :num).
                         ((((==>) :bool->bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((index :num->num->num) (a :num))
                               (n :num))))
                            (((num_divides :num->num->bool)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((((+) :num->num->num) (v :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((-) :num->num->num) (a :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (a :num))
                                (a' :num))))
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a' :num)) (EMPTY :num->bool))))))
                           ((((<=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num)))
                                 ((num_gcd :num#num->num)
                                  ((((,) :num->num->num#num) (t :num))
                                   ((((-) :num->num->num) (p :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))))))
                            ((phi :num->num) (n :num))))))))))
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      (((!) :(num->bool)->bool)
                       (\(a' :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((\/) :bool->bool->bool)
                               ((((<=) :num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (((index :num->num->num) (a :num))
                                 (n :num))))
                              (((num_divides :num->num->bool)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((((+) :num->num->num) (v :num))
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((-) :num->num->num) (a :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))
                           (((~) :bool->bool)
                            ((((\/) :bool->bool->bool)
                              ((((<=) :num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((index :num->num->num) (a' :num))
                                (n :num))))
                             (((num_divides :num->num->bool)
                               ((((EXP) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((((+) :num->num->num) (v :num))
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((-) :num->num->num) (a' :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (a :num))
                               (a' :num))))
                            ((((=) :(num->bool)->(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a :num))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a' :num)) (EMPTY :num->bool))))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              (\(p :num).
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num)))
                                ((num_gcd :num#num->num)
                                 ((((,) :num->num->num#num) (t :num))
                                  ((((-) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           ((phi :num->num) (n :num))))))))))) [301]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,33,35,38,145,300;
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      (((!) :(num->bool)->bool)
                       (\(a' :num).
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (a :num))
                                (a' :num))))
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a' :num)) (EMPTY :num->bool))))))
                           ((((<=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num)))
                                 ((num_gcd :num#num->num)
                                  ((((,) :num->num->num#num) (t :num))
                                   ((((-) :num->num->num) (p :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))))))
                            ((phi :num->num) (n :num)))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (a' :num))
                               (a :num))))
                            ((((=) :(num->bool)->(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a' :num))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num)) (EMPTY :num->bool))))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              (\(p :num).
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num)))
                                ((num_gcd :num#num->num)
                                 ((((,) :num->num->num#num) (t :num))
                                  ((((-) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           ((phi :num->num) (n :num))))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(a' :num).
                         ((((==>) :bool->bool->bool)
                           ((\(p :num).
                             ((((\/) :bool->bool->bool)
                               ((((<=) :num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (((index :num->num->num) (p :num))
                                 (n :num))))
                              (((num_divides :num->num->bool)
                                ((((EXP) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((((+) :num->num->num) (v :num))
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((-) :num->num->num) (p :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            (a :num)))
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (a :num))
                                (a' :num))))
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a :num))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a' :num)) (EMPTY :num->bool))))))
                           ((((<=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   (v :num)))
                                 ((num_gcd :num#num->num)
                                  ((((,) :num->num->num#num) (t :num))
                                   ((((-) :num->num->num) (p :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))))))
                            ((phi :num->num) (n :num))))))))))
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      (((!) :(num->bool)->bool)
                       (\(a' :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((\(p :num).
                               ((((\/) :bool->bool->bool)
                                 ((((<=) :num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (((index :num->num->num) (p :num))
                                   (n :num))))
                                (((num_divides :num->num->bool)
                                  ((((EXP) :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   ((((+) :num->num->num) (v :num))
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))))
                                 ((((-) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (a :num))))
                           (((~) :bool->bool)
                            ((\(p :num).
                              ((((\/) :bool->bool->bool)
                                ((((<=) :num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (((index :num->num->num) (p :num))
                                  (n :num))))
                               (((num_divides :num->num->bool)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((((+) :num->num->num) (v :num))
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))
                                ((((-) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (a' :num)))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (a :num))
                               (a' :num))))
                            ((((=) :(num->bool)->(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((prime :num->bool) (p :num)))
                                     (((num_divides :num->num->bool)
                                       (p :num)) (n :num)))) (p :num)))))))
                             ((((INSERT) :num->(num->bool)->num->bool)
                               (a :num))
                              ((((INSERT) :num->(num->bool)->num->bool)
                                (a' :num)) (EMPTY :num->bool))))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     ((((/\) :bool->bool->bool)
                                       ((prime :num->bool) (p :num)))
                                      (((num_divides :num->num->bool)
                                        (p :num)) (n :num)))) (p :num)))))))
                              (\(p :num).
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  (v :num)))
                                ((num_gcd :num#num->num)
                                 ((((,) :num->num->num#num) (t :num))
                                  ((((-) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           ((phi :num->num) (n :num))))))))))) [302]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,9,8,7,11,14,13,33,35,38,301;
                  (((?) :((num->bool)->bool)->bool)
                   (\(P :num->bool).
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(a :num).
                        (((!) :(num->bool)->bool)
                         (\(a' :num).
                          ((((==>) :bool->bool->bool)
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool) (a :num))
                                  (a' :num))))
                               ((((=) :(num->bool)->(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       ((((/\) :bool->bool->bool)
                                         ((prime :num->bool) (p :num)))
                                        (((num_divides :num->num->bool)
                                          (p :num)) (n :num))))
                                      (p :num)))))))
                                ((((INSERT) :num->(num->bool)->num->bool)
                                  (a :num))
                                 ((((INSERT) :num->(num->bool)->num->bool)
                                   (a' :num)) (EMPTY :num->bool))))))
                             ((((<=) :num->num->bool)
                               ((((*) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        ((((/\) :bool->bool->bool)
                                          ((prime :num->bool) (p :num)))
                                         (((num_divides :num->num->bool)
                                           (p :num)) (n :num))))
                                       (p :num)))))))
                                 (\(p :num).
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num)))
                                   ((num_gcd :num#num->num)
                                    ((((,) :num->num->num#num)
                                      (t :num))
                                     ((((-) :num->num->num) (p :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))))))))
                              ((phi :num->num) (n :num)))))
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool) (a' :num))
                                 (a :num))))
                              ((((=) :(num->bool)->(num->bool)->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a' :num))
                                ((((INSERT) :num->(num->bool)->num->bool)
                                  (a :num)) (EMPTY :num->bool))))))
                            ((((<=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       ((((/\) :bool->bool->bool)
                                         ((prime :num->bool) (p :num)))
                                        (((num_divides :num->num->bool)
                                          (p :num)) (n :num))))
                                      (p :num)))))))
                                (\(p :num).
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num)))
                                  ((num_gcd :num#num->num)
                                   ((((,) :num->num->num#num) (t :num))
                                    ((((-) :num->num->num) (p :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))))))))
                             ((phi :num->num) (n :num))))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(a :num).
                         (((!) :(num->bool)->bool)
                          (\(a' :num).
                           ((((==>) :bool->bool->bool)
                             ((P :num->bool) (a :num)))
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool) (a :num))
                                  (a' :num))))
                               ((((=) :(num->bool)->(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       ((((/\) :bool->bool->bool)
                                         ((prime :num->bool) (p :num)))
                                        (((num_divides :num->num->bool)
                                          (p :num)) (n :num))))
                                      (p :num)))))))
                                ((((INSERT) :num->(num->bool)->num->bool)
                                  (a :num))
                                 ((((INSERT) :num->(num->bool)->num->bool)
                                   (a' :num)) (EMPTY :num->bool))))))
                             ((((<=) :num->num->bool)
                               ((((*) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        ((((/\) :bool->bool->bool)
                                          ((prime :num->bool) (p :num)))
                                         (((num_divides :num->num->bool)
                                           (p :num)) (n :num))))
                                       (p :num)))))))
                                 (\(p :num).
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num)
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     (v :num)))
                                   ((num_gcd :num#num->num)
                                    ((((,) :num->num->num#num)
                                      (t :num))
                                     ((((-) :num->num->num) (p :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))))))))
                              ((phi :num->num) (n :num))))))))))
                      (((!) :(num->bool)->bool)
                       (\(a :num).
                        (((!) :(num->bool)->bool)
                         (\(a' :num).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((P :num->bool) (a :num))))
                             (((~) :bool->bool)
                              ((P :num->bool) (a' :num)))))
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool) (a :num))
                                 (a' :num))))
                              ((((=) :(num->bool)->(num->bool)->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((/\) :bool->bool->bool)
                                        ((prime :num->bool) (p :num)))
                                       (((num_divides :num->num->bool)
                                         (p :num)) (n :num))))
                                     (p :num)))))))
                               ((((INSERT) :num->(num->bool)->num->bool)
                                 (a :num))
                                ((((INSERT) :num->(num->bool)->num->bool)
                                  (a' :num)) (EMPTY :num->bool))))))
                            ((((<=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       ((((/\) :bool->bool->bool)
                                         ((prime :num->bool) (p :num)))
                                        (((num_divides :num->num->bool)
                                          (p :num)) (n :num))))
                                      (p :num)))))))
                                (\(p :num).
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num)
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    (v :num)))
                                  ((num_gcd :num#num->num)
                                   ((((,) :num->num->num#num) (t :num))
                                    ((((-) :num->num->num) (p :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))))))))
                             ((phi :num->num) (n :num))))))))))))) [303]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p. 2 <= index p n \\/ 2 EXP (v + 2) divides p - 1")),5,4,3,9,8,7,11,14,13,33,35,38,302;
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    (((!) :(num->bool)->bool)
                     (\(a' :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool) (a :num)) (a' :num))))
                         ((((=) :(num->bool)->(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))
                          ((((INSERT) :num->(num->bool)->num->bool)
                            (a :num))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (a' :num)) (EMPTY :num->bool))))))
                       ((((<=) :num->num->bool)
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((prime :num->bool) (p :num)))
                                   (((num_divides :num->num->bool)
                                     (p :num)) (n :num)))) (p :num)))))))
                           (\(p :num).
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (v :num)))
                             ((num_gcd :num#num->num)
                              ((((,) :num->num->num#num) (t :num))
                               ((((-) :num->num->num) (p :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))))
                        ((phi :num->num) (n :num)))))))) [304]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "!P. (!p q. R p q ==> R q p) /\\\n          (!p q. P p ==> R p q) /\\\n          (!p q. ~P p /\\ ~P q ==> R p q)\n          ==> !p q. R p q"))),5,4,3,9,8,7,11,14,13,33,35,38,303;
                  ((((==>) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      (((?) :(num->bool)->bool)
                       (\(a' :num).
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool) (a :num)) (a' :num))))
                         ((((=) :(num->bool)->(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((prime :num->bool) (p :num)))
                                  (((num_divides :num->num->bool)
                                    (p :num)) (n :num)))) (p :num)))))))
                          ((((INSERT) :num->(num->bool)->num->bool)
                            (a :num))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (a' :num)) (EMPTY :num->bool))))))))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [305]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,9,8,7,11,14,13,33,35,38,304;
                  ((((==>) :bool->bool->bool)
                    ((((HAS_SIZE) :(num->bool)->num->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [306]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),5,4,3,9,8,7,11,14,13,33,35,38,305;
                  ((((==>) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num))))))))
                       ((NUMERAL :num->num) (_0 :num))))
                     ((((\/) :bool->bool->bool)
                       ((((<=) :num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num)))))))))
                      ((((\/) :bool->bool->bool)
                        ((((HAS_SIZE) :(num->bool)->num->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((prime :num->bool) (p :num)))
                                 (((num_divides :num->num->bool)
                                   (p :num)) (n :num)))) (p :num)))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((((HAS_SIZE) :(num->bool)->num->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((prime :num->bool) (p :num)))
                                (((num_divides :num->num->bool)
                                  (p :num)) (n :num)))) (p :num)))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((prime :num->bool) (p :num)))
                               (((num_divides :num->num->bool)
                                 (p :num)) (n :num)))) (p :num)))))))
                       (\(p :num).
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (v :num)))
                         ((num_gcd :num#num->num)
                          ((((,) :num->num->num#num) (t :num))
                           ((((-) :num->num->num) (p :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))
                    ((phi :num->num) (n :num)))) [307]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN MP_TAC)),5,4,3,9,8,7,11,14,13,33,35,38,43,44,144,306;
                  8 *
                  (nproduct:(num->bool)->(num->num)->num)
                  {(p:num) | (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)}
                  (\(p:num).
                       2 EXP (v:num) *
                       (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                  (phi:num->num) (n:num) [308] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "CARD {p | prime p /\\ p divides n} = 0 \\/\n    3 <= CARD {p | prime p /\\ p divides n} \\/\n    {p | prime p /\\ p divides n} HAS_SIZE 1 \\/\n    {p | prime p /\\ p divides n} HAS_SIZE 2")
  MP_TAC),5,4,3,9,8,7,11,14,13,33,35,38,40,307;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,11,14,13,33,35,38,308;
                8 *
                (nproduct:(num->bool)->(num->num)->num)
                {(p:num) | (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num)}
                (\(p:num).
                     2 EXP (v:num) *
                     (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                (phi:num->num) (n:num) [309]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | prime p /\\ p divides n}") ASSUME_TAC),5,4,3,9,8,7,11,14,13,33,35,36,37;
                2 *
                (nproduct:(num->bool)->(num->num)->num)
                {(p:num) | (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num) (n:num)}
                (\(p:num).
                     2 EXP (v:num) *
                     (num_gcd:num#num->num) ((t:num),(p:num) - 1)) <=
                (phi:num->num) (n:num) DIV 4 [310]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * x <= y DIV 4 <=> 8 * x <= y")]),5,4,3,9,8,7,11,14,13,33,35,309;
                ((((==>) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (a :num))
                              (n :num)))
                            (((miller_rabin_pseudoprime :num->num->bool)
                              (a :num)) (n :num)))) (a :num))))))))
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((prime :num->bool) (p :num)))
                             (((num_divides :num->num->bool) (p :num))
                              (n :num)))) (p :num)))))))
                     (\(p :num).
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (v :num)))
                       ((num_gcd :num#num->num)
                        ((((,) :num->num->num#num) (t :num))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))
                 ((((<=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num))))))))
                  ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))) [311]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LE_TRANS)),5,4,3,9,8,7,11,14,13,33,35,310;
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((~) :bool->bool) ((prime :num->bool) (n :num))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (s :num))) (t :num)))
                        ((((-) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((/\) :bool->bool->bool)
                        ((ODD :num->bool) (t :num)))
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          ((((/\) :bool->bool->bool)
                            (((num_divides :num->num->bool) (p :num))
                             (n :num)))
                           (((~) :bool->bool)
                            (((num_divides :num->num->bool)
                              ((((EXP) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((((+) :num->num->num) (v :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((-) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(a :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (a :num))
                               (n :num)))
                             (((miller_rabin_pseudoprime :num->num->bool)
                               (a :num)) (n :num)))) (a :num))))))))
                    ((((*) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((prime :num->bool) (p :num)))
                              (((num_divides :num->num->bool) (p :num))
                               (n :num)))) (p :num)))))))
                      (\(p :num).
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (v :num)))
                        ((num_gcd :num#num->num)
                         ((((,) :num->num->num#num) (t :num))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))))
                 ((((<=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (a :num)) (n :num)))
                           (((miller_rabin_pseudoprime :num->num->bool)
                             (a :num)) (n :num)))) (a :num))))))))
                  ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))) [312]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,7,11,14,13,33,35,311;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "n:num";
     parse_term "s:num";
     parse_term "t:num";
     parse_term "v:num"] MILLER_RABIN_PSEUDOPRIME_BOUND_GEN)),5,4,3,9,8,7,11,14,13,33,35,312;
              (?(p:num).
                   ((prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)) /\
                   ~(num_divides:num->num->bool) (2 EXP ((v:num) + 2))
                    ((p:num) - 1))
              ==> (CARD:(num->bool)->num)
                  {(a:num) | (a:num) < (n:num) /\
                             (miller_rabin_pseudoprime:num->num->bool)
                             (a:num)
                             (n:num)} <=
                  (phi:num->num) (n:num) DIV 4 [313]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),5,4,3,9,8,7,11,14,13,33,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "~(v + 2 <= v + 1)"); NOT_FORALL_THM; NOT_IMP]),5,4,3,9,8,7,11,14,13,33,313;
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> (num_divides:num->num->bool) (2 EXP ((v:num) + 1))
                     ((p:num) - 1)) /\
            (!(x:num).
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_divides:num->num->bool) (2 EXP (x:num))
                          ((p:num) - 1))
                 ==> (x:num) <= (v:num) + 1)
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                (phi:num->num) (n:num) DIV 4 [314]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "v + 2"))))),5,4,3,9,8,7,11,14,13,32;
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> (num_divides:num->num->bool)
                     (2 EXP (SUC:num->num) (v:num))
                     ((p:num) - 1)) /\
            (!(x:num).
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_divides:num->num->bool) (2 EXP (x:num))
                          ((p:num) - 1))
                 ==> (x:num) <= (SUC:num->num) (v:num))
            ==> (CARD:(num->bool)->num)
                {(a:num) | (a:num) < (n:num) /\
                           (miller_rabin_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num)} <=
                (phi:num->num) (n:num) DIV 4 [315]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),5,4,3,9,8,7,11,14,13,314;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,9,8,7,11,14,13,315;
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (n :num))))
                     (((num_divides :num->num->bool)
                       ((((EXP) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (m :num)))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num))))
                        (((num_divides :num->num->bool)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (x :num)))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))
                    ((((<=) :num->num->bool) (x :num)) (m :num)))))))
               ((((<=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (a :num)) (n :num)))
                         (((miller_rabin_pseudoprime :num->num->bool)
                           (a :num)) (n :num)))) (a :num))))))))
                ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (n :num))))
                    (((num_divides :num->num->bool)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((SUC :num->num) (m :num))))
                     ((((-) :num->num->num) (p :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))))))
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (n :num))))
                       (((num_divides :num->num->bool)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (x :num)))
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))
                   ((((<=) :num->num->bool) (x :num))
                    ((SUC :num->num) (m :num))))))))
              ((((<=) :num->num->bool)
                ((CARD :(num->bool)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(a :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (a :num)) (n :num)))
                        (((miller_rabin_pseudoprime :num->num->bool)
                          (a :num)) (n :num)))) (a :num))))))))
               ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))) [316]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num")),5,4,3,9,8,7,11,14,13,31;
          ((((/\) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(p :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (n :num))))
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num) (_0 :num))))
                    ((((-) :num->num->num) (p :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(p :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (n :num))))
                      (((num_divides :num->num->bool)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (x :num)))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))))
                  ((((<=) :num->num->bool) (x :num))
                   ((NUMERAL :num->num) (_0 :num))))))))
             ((((<=) :num->num->bool)
               ((CARD :(num->bool)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(a :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (a :num)) (n :num)))
                       (((miller_rabin_pseudoprime :num->num->bool)
                         (a :num)) (n :num)))) (a :num))))))))
              ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
           (((!) :(num->bool)->bool)
            (\(m :num).
             ((((==>) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(p :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (n :num))))
                      (((num_divides :num->num->bool)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (m :num)))
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))))
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((prime :num->bool) (p :num)))
                           (((num_divides :num->num->bool) (p :num))
                            (n :num))))
                         (((num_divides :num->num->bool)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (x :num)))
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))
                     ((((<=) :num->num->bool) (x :num)) (m :num)))))))
                ((((<=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(a :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (a :num)) (n :num)))
                          (((miller_rabin_pseudoprime :num->num->bool)
                            (a :num)) (n :num)))) (a :num))))))))
                 ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (n :num))))
                     (((num_divides :num->num->bool)
                       ((((EXP) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((SUC :num->num) (m :num))))
                      ((((-) :num->num->num) (p :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))))))
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (n :num))))
                        (((num_divides :num->num->bool)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (x :num)))
                         ((((-) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))
                    ((((<=) :num->num->bool) (x :num))
                     ((SUC :num->num) (m :num))))))))
               ((((<=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(a :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (a :num)) (n :num)))
                         (((miller_rabin_pseudoprime :num->num->bool)
                           (a :num)) (n :num)))) (a :num))))))))
                ((((DIV) :num->num->num) ((phi :num->num) (n :num)))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [317]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,11,14,13,30,316;
          !(m:num).
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) (2 EXP (m:num))
                       ((p:num) - 1)) /\
              (!(x:num).
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)
                        ==> (num_divides:num->num->bool)
                            (2 EXP (x:num))
                            ((p:num) - 1))
                   ==> (x:num) <= (m:num))
              ==> (CARD:(num->bool)->num)
                  {(a:num) | (a:num) < (n:num) /\
                             (miller_rabin_pseudoprime:num->num->bool)
                             (a:num)
                             (n:num)} <=
                  (phi:num->num) (n:num) DIV 4 [318]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),5,4,3,9,8,7,11,14,13,317;
          (?(m:num).
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) (2 EXP (m:num))
                        ((p:num) - 1)) /\
               (!(x:num).
                    (!(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool)
                             (2 EXP (x:num))
                             ((p:num) - 1))
                    ==> (x:num) <= (m:num)))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) DIV 4 [319]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,9,8,7,11,14,13,318;
          ((?(x:num).
                !(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) (2 EXP (x:num))
                        ((p:num) - 1)) /\
           (?(M:num).
                !(x:num).
                    (!(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool)
                             (2 EXP (x:num))
                             ((p:num) - 1))
                    ==> (x:num) <= (M:num))
           ==> (?(m:num).
                    (!(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool)
                             (2 EXP (m:num))
                             ((p:num) - 1)) /\
                    (!(x:num).
                         (!(p:num).
                              (prime:num->bool) (p:num) /\
                              (num_divides:num->num->bool) (p:num)
                              (n:num)
                              ==> 
                              (num_divides:num->num->bool)
                              (2 EXP (x:num))
                              ((p:num) - 1))
                         ==> (x:num) <= (m:num))))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) DIV 4 [320]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,9,8,7,11,14,13,26,319;
          ((?(x:num).
                (\(v:num).
                     !(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool)
                             (2 EXP (v:num))
                             ((p:num) - 1))
                (x:num)) /\
           (?(M:num).
                !(x:num).
                    (\(v:num).
                         !(p:num).
                             (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)
                             ==> 
                             (num_divides:num->num->bool)
                             (2 EXP (v:num))
                             ((p:num) - 1))
                    (x:num)
                    ==> (x:num) <= (M:num))
           ==> (?(m:num).
                    (\(v:num).
                         !(p:num).
                             (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)
                             ==> 
                             (num_divides:num->num->bool)
                             (2 EXP (v:num))
                             ((p:num) - 1))
                    (m:num) /\
                    (!(x:num).
                         (\(v:num).
                              !(p:num).
                               (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)
                               ==> 
                               (num_divides:num->num->bool)
                               (2 EXP (v:num))
                               ((p:num) - 1))
                         (x:num)
                         ==> (x:num) <= (m:num))))
          ==> (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) DIV 4 [321]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,9,8,7,11,14,13,320;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (SPEC
           (parse_term
              "\\v. !p. prime p /\\ p divides n ==> 2 EXP v divides p - 1")
           num_MAX)))),5,4,3,9,8,7,11,14,13,321;
        (?(m:num).
             2 EXP (s:num) * (m:num) = (n:num) - 1 /\
             (ODD:num->bool) (m:num))
        ==> (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            (phi:num->num) (n:num) DIV 4 [322]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num") STRIP_ASSUME_TAC)),5,4,3,9,8,7,11,12;
        (?(m:num).
             2 EXP (s:num) * (m:num) = (n:num) - 1 /\
             ~(num_divides:num->num->bool) 2 (m:num))
        ==> (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            (phi:num->num) (n:num) DIV 4 [323]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_2; NOT_EVEN]),5,4,3,9,8,7,11,322;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "n - 1 = 0 <=> n = 0 \\/ n = 1"); ARITH_EQ]),5,4,3,9,8,7,11,323;
      (?(m:num).
           2 EXP (index:num->num->num) 2 ((n:num) - 1) * (m:num) =
           (n:num) - 1 /\
           ((n:num) - 1 = 0 \/
            2 = 1 \/
            ~(num_divides:num->num->bool) 2 (m:num)))
      ==> (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          (phi:num->num) (n:num) DIV 4 [324]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "s = index 2 (n - 1)")),5,4,3,9,8,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "n - 1"; parse_term "2"] INDEX_DECOMPOSITION)),5,4,3,9,8,7,324;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,6;
  (ODD:num->bool) (n:num) /\ ~(prime:num->bool) (n:num) /\ 9 < (n:num)
  ==> (CARD:(num->bool)->num)
      {(a:num) | (a:num) < (n:num) /\
                 (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num)} <=
      (phi:num->num) (n:num) DIV 4 [325] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> then_ (ASM_CASES_TAC t) (ASM_REWRITE_TAC [ARITH]))
  [parse_term "n = 0"; parse_term "n = 1"; parse_term "n = 2"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT]),325;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* There are no non-trivial absolute Miller-Rabin pseudoprimes               *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_MILLER_RABIN_PSEUDOPRIME = Miz3_inline.prove
 (`!n. (!a. coprime(a,n) ==> miller_rabin_pseudoprime a n) <=>
       n = 1 \/ prime n`,
  ("@binding:Examples/miller_rabin.ml:623:4:ABSOLUTE_MILLER_RABIN_PSEUDOPRIME:0", {miz|!(n:num).
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)) =
    ((n:num) = 1 \/ (prime:num->bool) (n:num)) [1]
proof
  let n be num;
  (n:num) = 1
  ==> (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      ((n:num) = 1 \/ (prime:num->bool) (n:num)) [2]
  proof
    assume (n:num) = 1 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MILLER_RABIN_PSEUDOPRIME_MOD_1]),3;
  ~((n:num) = 1)
  ==> (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      ((n:num) = 1 \/ (prime:num->bool) (n:num)) [4]
  proof
    assume ~((n:num) = 1) [5];
    (n:num) = 2
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num))
    ==> (prime:num->bool) (n:num) [6]
    proof
      assume (n:num) = 2 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_2]),5,7;
    ~((n:num) = 2)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num))
    ==> (prime:num->bool) (n:num) [8]
    proof
      assume ~((n:num) = 2) [9];
      (ODD:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num))
      ==> (prime:num->bool) (n:num) [10]
      proof
        assume (ODD:num->bool) (n:num) [11];
        (n:num) > 9
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num))
        ==> (prime:num->bool) (n:num) [12]
        proof
          assume (n:num) > 9 [13];
          ~(prime:num->bool) (n:num)
          ==> ~(!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> (miller_rabin_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)) [14]
          proof
            assume ~(prime:num->bool) (n:num) [15];
            !(x:num).
                (x:num) < (n:num) /\
                (miller_rabin_pseudoprime:num->num->bool) (x:num)
                (n:num)
                ==> (num_coprime:num#num->bool) ((x:num),(n:num)) /\
                    (x:num) < (n:num) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME]),5,9,11,13,15;
            ~((phi:num->num) (n:num) = 0) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PHI_EQ_0; ODD]),5,9,11,13,15;
            (CARD:(num->bool)->num)
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} <=
            (phi:num->num) (n:num) DIV 4 /\
            ~((phi:num->num) (n:num) = 0) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MILLER_RABIN_PSEUDOPRIME_BOUND_PHI]),5,9,11,13,15,17;
            ~((CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} =
              (phi:num->num) (n:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "a <= b DIV 4 /\\ ~(b = 0) ==> ~(a = b)"))),5,9,11,13,15,18;
            ~((CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} =
              (CARD:(num->bool)->num)
              {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                         (a:num) < (n:num)}) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM PHI_ALT]),5,9,11,13,15,19;
            (!(x:num).
                 (x:num) < (n:num) /\
                 (miller_rabin_pseudoprime:num->num->bool) (x:num)
                 (n:num)
                 ==> (num_coprime:num#num->bool) ((x:num),(n:num)) /\
                     (x:num) < (n:num)) /\
            ~((CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} =
              (CARD:(num->bool)->num)
              {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                         (a:num) < (n:num)}) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,9,11,13,15,16,20;
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(a :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (a :num)) (n :num)))
                       (((miller_rabin_pseudoprime :num->num->bool)
                         (a :num)) (n :num)))) (a :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(a :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (a :num)) (n :num))))
                      ((((<) :num->num->bool) (a :num)) (n :num))))
                    (a :num))))))))
             (((~) :bool->bool)
              ((((=) :num->num->bool)
                ((CARD :(num->bool)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(a :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (a :num)) (n :num)))
                        (((miller_rabin_pseudoprime :num->num->bool)
                          (a :num)) (n :num)))) (a :num))))))))
               ((CARD :(num->bool)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(a :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (a :num)) (n :num))))
                       ((((<) :num->num->bool) (a :num)) (n :num))))
                     (a :num)))))))))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),5,9,11,13,15,21;
            {(a:num) | (a:num) < (n:num) /\
                       (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} PSUBSET
            {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                       (a:num) < (n:num)} [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET_IMP),5,9,11,13,15,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "{a | a < n /\\ miller_rabin_pseudoprime a n} PSUBSET\n      {a | coprime(a,n) /\\ a < n}\n      ==> ~(!a. coprime (a,n) ==> miller_rabin_pseudoprime a n)"))),5,9,11,13,15,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),5,9,11,13,14;
        ~((n:num) > 9)
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                     (n:num))
        ==> (prime:num->bool) (n:num) [24]
        proof
          assume ~((n:num) > 9) [25];
          (n:num) < 10
          ==> ~((n:num) = 1)
          ==> ~((n:num) = 2)
          ==> (ODD:num->bool) (n:num)
          ==> ~((n:num) > 9)
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num))
          ==> (prime:num->bool) (n:num) [26]
          proof
            assume (n:num) < 10 [27];
            ~(2 MOD 9 = 1 MOD 9 \/
              ~(~(2 EXP (2 EXP 0 * 1) MOD 9 = 8 MOD 9) /\
                ~(2 EXP (2 EXP 1 * 1) MOD 9 = 8 MOD 9) /\
                ~(2 EXP (2 EXP 2 * 1) MOD 9 = 8 MOD 9))) [28]
              from CONV_TAC NUM_REDUCE_CONV;
            ~((2 == 1) ((num_mod:num->num->num->bool) 9) \/
              ~(~(2 EXP (2 EXP 0 * 1) == 8)
                 ((num_mod:num->num->num->bool) 9) /\
                ~(2 EXP (2 EXP 1 * 1) == 8)
                 ((num_mod:num->num->num->bool) 9) /\
                ~(2 EXP (2 EXP 2 * 1) == 8)
                 ((num_mod:num->num->num->bool) 9))) [29]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONG]),28;
            ~((2 == 1) ((num_mod:num->num->num->bool) 9) \/
              ~(!(i:num).
                    (i:num) < 3
                    ==> ~(2 EXP (2 EXP (i:num) * 1) == 8)
                         ((num_mod:num->num->num->bool) 9))) [30]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV EXPAND_CASES_CONV)),29;
            ~((2 == 1) ((num_mod:num->num->num->bool) 9) \/
              (?(i:num).
                   (i:num) < 3 /\
                   (2 EXP (2 EXP (i:num) * 1) == 8)
                   ((num_mod:num->num->num->bool) 9))) [31]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MESON [] (parse_term "(?x. P x /\\ Q x) <=> ~(!x. P x ==> ~Q x)")]),30;
            ~((2 EXP
               (2 EXP 3 DIV 2 EXP (3 * (if 2 <= 1 then 0 else 1))) ==
               1)
              ((num_mod:num->num->num->bool) 9) \/
              (?(i:num).
                   (i:num) < 3 * (if 2 <= 1 then 0 else 1) /\
                   (2 EXP
                    (2 EXP (i:num) *
                     2 EXP 3 DIV 2 EXP (3 * (if 2 <= 1 then 0 else 1))) ==
                    2 EXP 3)
                   ((num_mod:num->num->num->bool) 9))) [32]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),31;
            ~(let (e:num) = 3 * (if 2 <= 1 then 0 else 1) in
              let (k:num) = 2 EXP 3 DIV 2 EXP (e:num) in
              (2 EXP (k:num) == 1) ((num_mod:num->num->num->bool) 9) \/
              (?(i:num).
                   (i:num) < (e:num) /\
                   (2 EXP (2 EXP (i:num) * (k:num)) == 2 EXP 3)
                   ((num_mod:num->num->num->bool) 9))) [33]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),32;
            ~(let (e:num) = (index:num->num->num) 2 (2 EXP 3) in
              let (k:num) = 2 EXP 3 DIV 2 EXP (e:num) in
              (2 EXP (k:num) == 1) ((num_mod:num->num->num->bool) 9) \/
              (?(i:num).
                   (i:num) < (e:num) /\
                   (2 EXP (2 EXP (i:num) * (k:num)) == 2 EXP 3)
                   ((num_mod:num->num->num->bool) 9))) [34]
              by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INDEX_EXP; INDEX_REFL; PRIME_2]),33;
            ~(let (e:num) = (index:num->num->num) 2 8 in
              let (k:num) = 8 DIV 2 EXP (e:num) in
              (2 EXP (k:num) == 1) ((num_mod:num->num->num->bool) 9) \/
              (?(i:num).
                   (i:num) < (e:num) /\
                   (2 EXP (2 EXP (i:num) * (k:num)) == 8)
                   ((num_mod:num->num->num->bool) 9))) [35]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "8 = 2 EXP 3")]),34;
            ~(9 = 2 \/
              (ODD:num->bool) 9 /\
              (let (e:num) = (index:num->num->num) 2 (9 - 1) in
               let (k:num) = (9 - 1) DIV 2 EXP (e:num) in
               (2 EXP (k:num) == 1) ((num_mod:num->num->num->bool) 9) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    (2 EXP (2 EXP (i:num) * (k:num)) == 9 - 1)
                    ((num_mod:num->num->num->bool) 9)))) [36]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),35;
            ((T:bool)
             ==> (miller_rabin_pseudoprime:num->num->bool) 2 9)
            ==> (F:bool) [37]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [miller_rabin_pseudoprime]),36;
            ((num_coprime:num#num->bool) (2,9)
             ==> (miller_rabin_pseudoprime:num->num->bool) 2 9)
            ==> (F:bool) [38]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV COPRIME_CONV)),37;
            ~(!(a:num).
                  (num_coprime:num#num->bool) ((a:num),9)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      9) [39]
              by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "2")))),38;
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),3)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      3)
             ==> (T:bool)) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),5)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      5)
             ==> (T:bool)) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),7)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      7)
             ==> (T:bool)) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),9)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      9)
             ==> (F:bool)) [40]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),39;
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),3)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      3)
             ==> (prime:num->bool) 3) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),5)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      5)
             ==> (prime:num->bool) 5) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),7)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      7)
             ==> (prime:num->bool) 7) /\
            ((!(a:num).
                  (num_coprime:num#num->bool) ((a:num),9)
                  ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                      9)
             ==> (prime:num->bool) 9) [41]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV)),40;
            (~(0 = 1)
             ==> ~(0 = 2)
             ==> (ODD:num->bool) 0
             ==> ~(0 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),0)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          0)
             ==> (prime:num->bool) 0) /\
            (~(3 = 1)
             ==> ~(3 = 2)
             ==> (ODD:num->bool) 3
             ==> ~(3 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),3)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          3)
             ==> (prime:num->bool) 3) /\
            (~(4 = 1)
             ==> ~(4 = 2)
             ==> (ODD:num->bool) 4
             ==> ~(4 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),4)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          4)
             ==> (prime:num->bool) 4) /\
            (~(5 = 1)
             ==> ~(5 = 2)
             ==> (ODD:num->bool) 5
             ==> ~(5 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),5)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          5)
             ==> (prime:num->bool) 5) /\
            (~(6 = 1)
             ==> ~(6 = 2)
             ==> (ODD:num->bool) 6
             ==> ~(6 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),6)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          6)
             ==> (prime:num->bool) 6) /\
            (~(7 = 1)
             ==> ~(7 = 2)
             ==> (ODD:num->bool) 7
             ==> ~(7 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),7)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          7)
             ==> (prime:num->bool) 7) /\
            (~(8 = 1)
             ==> ~(8 = 2)
             ==> (ODD:num->bool) 8
             ==> ~(8 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),8)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          8)
             ==> (prime:num->bool) 8) /\
            (~(9 = 1)
             ==> ~(9 = 2)
             ==> (ODD:num->bool) 9
             ==> ~(9 > 9)
             ==> (!(a:num).
                      (num_coprime:num#num->bool) ((a:num),9)
                      ==> (miller_rabin_pseudoprime:num->num->bool)
                          (a:num)
                          9)
             ==> (prime:num->bool) 9) [42]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),41;
            !(n:num).
                (n:num) < 10
                ==> ~((n:num) = 1)
                ==> ~((n:num) = 2)
                ==> (ODD:num->bool) (n:num)
                ==> ~((n:num) > 9)
                ==> (!(a:num).
                         (num_coprime:num#num->bool) ((a:num),(n:num))
                         ==> (miller_rabin_pseudoprime:num->num->bool)
                             (a:num)
                             (n:num))
                ==> (prime:num->bool) (n:num) [43]
              by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC EXPAND_CASES_CONV),42;
            (n:num) < 10
            ==> ~((n:num) = 1)
            ==> ~((n:num) = 2)
            ==> (ODD:num->bool) (n:num)
            ==> ~((n:num) > 9)
            ==> (!(a:num).
                     (num_coprime:num#num->bool) ((a:num),(n:num))
                     ==> (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num))
            ==> (prime:num->bool) (n:num) [44]
              by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),43;
            ~((n:num) = 1)
            ==> ~((n:num) = 2)
            ==> (ODD:num->bool) (n:num)
            ==> ~((n:num) > 9)
            ==> (!(a:num).
                     (num_coprime:num#num->bool) ((a:num),(n:num))
                     ==> (miller_rabin_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num))
            ==> (prime:num->bool) (n:num) [45]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),27,44;
          qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),27,45;
          ~((n:num) < 10)
          ==> ~((n:num) = 1)
          ==> ~((n:num) = 2)
          ==> (ODD:num->bool) (n:num)
          ==> ~((n:num) > 9)
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num))
          ==> (prime:num->bool) (n:num) [46]
          proof
            assume ~((n:num) < 10) [47];
          qed by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),47;
          ~((n:num) = 1)
          ==> ~((n:num) = 2)
          ==> (ODD:num->bool) (n:num)
          ==> ~((n:num) > 9)
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> (miller_rabin_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num))
          ==> (prime:num->bool) (n:num) [48]
            by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < 10")),26,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,9,11,25,48;
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num))
        ==> (prime:num->bool) (n:num) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n > 9")),5,9,11,12,24;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,9,11,49;
      ~(ODD:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                   (n:num))
      ==> (prime:num->bool) (n:num) [50]
      proof
        assume ~(ODD:num->bool) (n:num) [51];
        (!(a:num). ~(num_coprime:num#num->bool) ((a:num),(n:num)))
        ==> (prime:num->bool) (n:num) [52]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [COPRIME_1]),5,9,51;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [miller_rabin_pseudoprime]),5,9,51,52;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
               (n:num))
      ==> (prime:num->bool) (n:num) [53]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "ODD n")),5,9,10,50;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_2]),5,9,53;
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num))
    ==> (prime:num->bool) (n:num) [54]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 2")),5,6,8;
    (prime:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (miller_rabin_pseudoprime:num->num->bool) (a:num)
                 (n:num)) [55]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PRIME_IMP_MILLER_RABIN_PSEUDOPRIME]),5;
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)) =
    (prime:num->bool) (n:num) [56]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,54,55;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MILLER_RABIN_PSEUDOPRIME_MOD_1]),5,56;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Less than 1/4 of numbers are pseudoprime bases, for any odd composite n.  *)
(* ------------------------------------------------------------------------- *)

let MILLER_RABIN_PSEUDOPRIME_BOUND_LT = Miz3_inline.prove
 (`!n. ODD n /\ ~prime n /\ ~(n = 1)
       ==> 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} < n`,
  ("@binding:Examples/miller_rabin.ml:665:4:MILLER_RABIN_PSEUDOPRIME_BOUND_LT:0", {miz|!(n:num). (ODD n /\ ~prime n /\ ~(n = 1)
==> 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} < n)
proof
  (((?) :((num->bool)->bool)->bool)
   (\(Q :num->bool).
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool) ((Q :num->bool) (n :num))))
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool) ((prime :num->bool) (n :num))))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
          ((((<) :num->num->bool)
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(a :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (a :num)) (n :num)))
                     (((miller_rabin_pseudoprime :num->num->bool)
                       (a :num)) (n :num)))) (a :num))))))))) (n :num)))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool) ((Q :num->bool) (n :num)))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool) ((prime :num->bool) (n :num))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((<) :num->num->bool)
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(a :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (a :num)) (n :num)))
                    (((miller_rabin_pseudoprime :num->num->bool)
                      (a :num)) (n :num)))) (a :num))))))))) (n :num))))))))) [sufficient]
  proof
    take \n. n < 10;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((<) :num->num->bool) (n :num))
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool) ((prime :num->bool) (n :num))))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
          ((((<) :num->num->bool)
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(a :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (a :num)) (n :num)))
                     (((miller_rabin_pseudoprime :num->num->bool) (a :num))
                      (n :num)))) (a :num))))))))) (n :num)))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<) :num->num->bool) (n :num))
          ((NUMERAL :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool) ((prime :num->bool) (n :num))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((<) :num->num->bool)
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(a :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (a :num)) (n :num)))
                    (((miller_rabin_pseudoprime :num->num->bool) (a :num))
                     (n :num)))) (a :num))))))))) (n :num))))))) [sufficient2]
    proof
      thus forall n.
          ~(n < 10)
          ==> ODD n /\ ~prime n /\ ~(n = 1)
          ==> 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} < n
      proof
        let n be num;
        n > 9
        ==> ODD n /\ ~prime n /\ ~(n = 1)
        ==> 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} < n [sufficient19]
        proof
          assume n > 9 [hyp];
          assume ODD n /\ ~prime n /\ ~(n = 1) [hyp2];
          4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= n - 1 /\
          n - 1 < n [sufficient20]
          proof
            thus 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= n - 1
            proof
              4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= phi n /\
              phi n <= n - 1 [sufficient21]
              proof
                4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= phi n [sufficient22] by (REWRITE_TAC [ARITH_RULE (parse_term "4 * m <= n <=> m <= n DIV 4")] THEN ASM_SIMP_TAC [MILLER_RABIN_PSEUDOPRIME_BOUND_PHI]), hyp, hyp2;
              qed by ASM_SIMP_TAC [PHI_LIMIT_STRONG], hyp, hyp2, sufficient22;
            qed by TRANS_TAC LE_TRANS (parse_term "phi n"), hyp, hyp2, sufficient21;
            thus n - 1 < n by ASM_ARITH_TAC, hyp, hyp2;
          end;
        qed by TRANS_TAC LET_TRANS (parse_term "n - 1"), hyp, hyp2, sufficient20;
      qed by REWRITE_TAC [ARITH_RULE (parse_term "~(n < 10) <=> n > 9")], sufficient19;
      thus forall n.
          n < 10
          ==> ODD n /\ ~prime n /\ ~(n = 1)
          ==> 4 * CARD {a | a < n /\ miller_rabin_pseudoprime a n} < n
      proof
        (ODD 0 /\ ~prime 0 /\ ~(0 = 1)
         ==> 4 * CARD {a | a < 0 /\ miller_rabin_pseudoprime a 0} < 0) /\
        (ODD 2 /\ ~prime 2 /\ ~(2 = 1)
         ==> 4 * CARD {a | a < 2 /\ miller_rabin_pseudoprime a 2} < 2) /\
        (ODD 3 /\ ~prime 3 /\ ~(3 = 1)
         ==> 4 * CARD {a | a < 3 /\ miller_rabin_pseudoprime a 3} < 3) /\
        (ODD 4 /\ ~prime 4 /\ ~(4 = 1)
         ==> 4 * CARD {a | a < 4 /\ miller_rabin_pseudoprime a 4} < 4) /\
        (ODD 5 /\ ~prime 5 /\ ~(5 = 1)
         ==> 4 * CARD {a | a < 5 /\ miller_rabin_pseudoprime a 5} < 5) /\
        (ODD 6 /\ ~prime 6 /\ ~(6 = 1)
         ==> 4 * CARD {a | a < 6 /\ miller_rabin_pseudoprime a 6} < 6) /\
        (ODD 7 /\ ~prime 7 /\ ~(7 = 1)
         ==> 4 * CARD {a | a < 7 /\ miller_rabin_pseudoprime a 7} < 7) /\
        (ODD 8 /\ ~prime 8 /\ ~(8 = 1)
         ==> 4 * CARD {a | a < 8 /\ miller_rabin_pseudoprime a 8} < 8) /\
        (ODD 9 /\ ~prime 9 /\ ~(9 = 1)
         ==> 4 * CARD {a | a < 9 /\ miller_rabin_pseudoprime a 9} < 9) [sufficient3]
        proof
          (~prime 3 ==> 4 * CARD {a | a < 3 /\ miller_rabin_pseudoprime a 3} < 3) /\
          (~prime 5 ==> 4 * CARD {a | a < 5 /\ miller_rabin_pseudoprime a 5} < 5) /\
          (~prime 7 ==> 4 * CARD {a | a < 7 /\ miller_rabin_pseudoprime a 7} < 7) /\
          (~prime 9 ==> 4 * CARD {a | a < 9 /\ miller_rabin_pseudoprime a 9} < 9) [sufficient4]
          proof
            (~true ==> 4 * CARD {a | a < 3 /\ miller_rabin_pseudoprime a 3} < 3) /\
            (~true ==> 4 * CARD {a | a < 5 /\ miller_rabin_pseudoprime a 5} < 5) /\
            (~true ==> 4 * CARD {a | a < 7 /\ miller_rabin_pseudoprime a 7} < 7) /\
            (~false ==> 4 * CARD {a | a < 9 /\ miller_rabin_pseudoprime a 9} < 9) [sufficient5]
            proof
              4 * CARD {a | a < 9 /\ miller_rabin_pseudoprime a 9} < 9 [sufficient6]
              proof
                {a | a < 9 /\ miller_rabin_pseudoprime a 9} = {1, 8} [first]
                proof
                  (forall a. a IN {1, 8} ==> a < 9) /\
                  (forall a. a < 9 ==> (miller_rabin_pseudoprime a 9 <=> a IN {1, 8})) [sufficient7]
                  proof
                    (1 < 9 /\ 8 < 9) /\
                    (forall a. a < 9 ==> (miller_rabin_pseudoprime a 9 <=> a IN {1, 8})) [sufficient8]
                    proof
                      forall a. a < 9 ==> (miller_rabin_pseudoprime a 9 <=> a IN {1, 8}) [sufficient9]
                      proof
                        forall a. a < 9 ==> (miller_rabin_pseudoprime a 9 <=> a = 1 \/ a = 8) [sufficient10]
                        proof
                          forall a.
                              a < 9
                              ==> (9 = 2 \/
                                   ODD 9 /\
                                   (let e = index 2 (9 - 1) in
                                    let k = (9 - 1) DIV 2 EXP e in
                                    (a EXP k == 1) (mod 9) \/
                                    (exists i. i < e /\ (a EXP (2 EXP i * k) == 9 - 1) (mod 9))) <=>
                                   a = 1 \/ a = 8) [sufficient11]
                          proof
                            forall a.
                                a < 9
                                ==> ((let e = index 2 8 in
                                      let k = 8 DIV 2 EXP e in
                                      (a EXP k == 1) (mod 9) \/
                                      (exists i. i < e /\ (a EXP (2 EXP i * k) == 8) (mod 9))) <=>
                                     a = 1 \/ a = 8) [sufficient12]
                            proof
                              forall a.
                                  a < 9
                                  ==> ((let e = index 2 (2 EXP 3) in
                                        let k = 2 EXP 3 DIV 2 EXP e in
                                        (a EXP k == 1) (mod 9) \/
                                        (exists i. i < e /\ (a EXP (2 EXP i * k) == 2 EXP 3) (mod 9))) <=>
                                       a = 1 \/ a = 2 EXP 3) [sufficient13]
                              proof
                                forall a.
                                    a < 9
                                    ==> ((let e = 3 * (if 2 <= 1 then 0 else 1) in
                                          let k = 2 EXP 3 DIV 2 EXP e in
                                          (a EXP k == 1) (mod 9) \/
                                          (exists i. i < e /\ (a EXP (2 EXP i * k) == 2 EXP 3) (mod 9))) <=>
                                         a = 1 \/ a = 2 EXP 3) [sufficient14]
                                proof
                                  forall a.
                                      a < 9
                                      ==> ((a EXP (2 EXP 3 DIV 2 EXP (3 * (if 2 <= 1 then 0 else 1))) ==
                                            1)
                                           (mod 9) \/
                                           (exists i.
                                                i < 3 * (if 2 <= 1 then 0 else 1) /\
                                                (a EXP
                                                 (2 EXP i *
                                                  2 EXP 3 DIV 2 EXP (3 * (if 2 <= 1 then 0 else 1))) ==
                                                 2 EXP 3)
                                                (mod 9)) <=>
                                           a = 1 \/ a = 2 EXP 3) [sufficient15]
                                  proof
                                    forall a.
                                        a < 9
                                        ==> ((a EXP 1 == 1) (mod 9) \/
                                             (exists i. i < 3 /\ (a EXP (2 EXP i * 1) == 8) (mod 9)) <=>
                                             a = 1 \/ a = 8) [sufficient16]
                                    proof
                                      forall a.
                                          a < 9
                                          ==> ((a EXP 1 == 1) (mod 9) \/
                                               ~(forall i. i < 3 ==> ~(a EXP (2 EXP i * 1) == 8) (mod 9)) <=>
                                               a = 1 \/ a = 8) [sufficient17]
                                      proof
                                        ((0 EXP 1 == 1) (mod 9) \/
                                         ~(~(0 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(0 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(0 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         0 = 1 \/ 0 = 8) /\
                                        ((1 EXP 1 == 1) (mod 9) \/
                                         ~(~(1 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(1 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(1 EXP (2 EXP 2 * 1) == 8) (mod 9))) /\
                                        ((2 EXP 1 == 1) (mod 9) \/
                                         ~(~(2 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(2 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(2 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         2 = 1 \/ 2 = 8) /\
                                        ((3 EXP 1 == 1) (mod 9) \/
                                         ~(~(3 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(3 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(3 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         3 = 1 \/ 3 = 8) /\
                                        ((4 EXP 1 == 1) (mod 9) \/
                                         ~(~(4 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(4 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(4 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         4 = 1 \/ 4 = 8) /\
                                        ((5 EXP 1 == 1) (mod 9) \/
                                         ~(~(5 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(5 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(5 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         5 = 1 \/ 5 = 8) /\
                                        ((6 EXP 1 == 1) (mod 9) \/
                                         ~(~(6 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(6 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(6 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         6 = 1 \/ 6 = 8) /\
                                        ((7 EXP 1 == 1) (mod 9) \/
                                         ~(~(7 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(7 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(7 EXP (2 EXP 2 * 1) == 8) (mod 9)) <=>
                                         7 = 1 \/ 7 = 8) /\
                                        ((8 EXP 1 == 1) (mod 9) \/
                                         ~(~(8 EXP (2 EXP 0 * 1) == 8) (mod 9) /\
                                           ~(8 EXP (2 EXP 1 * 1) == 8) (mod 9) /\
                                           ~(8 EXP (2 EXP 2 * 1) == 8) (mod 9))) [sufficient18] by (REWRITE_TAC [CONG] THEN CONV_TAC NUM_REDUCE_CONV);
                                      qed by CONV_TAC (TOP_DEPTH_CONV EXPAND_CASES_CONV), sufficient18;
                                    qed by REWRITE_TAC
                                      [MESON [] (parse_term "(?x. P x /\\ Q x) <=> ~(!x. P x ==> ~Q x)")], sufficient17;
                                  qed by CONV_TAC NUM_REDUCE_CONV, sufficient16;
                                qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), sufficient15;
                              qed by SIMP_TAC [INDEX_EXP; INDEX_REFL; PRIME_2], sufficient14;
                            qed by REWRITE_TAC [ARITH_RULE (parse_term "8 = 2 EXP 3")], sufficient13;
                          qed by CONV_TAC NUM_REDUCE_CONV, sufficient12;
                        qed by REWRITE_TAC [miller_rabin_pseudoprime], sufficient11;
                      qed by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient10;
                    qed by CONV_TAC NUM_REDUCE_CONV, sufficient9;
                  qed by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY], sufficient8;
                qed by MATCH_MP_TAC
                  (SET_RULE
                     (parse_term
                        "(!i. i IN s ==> R i) /\\ (!i. R i ==> (P i <=> i IN s))\n      ==> {i | R i /\\ P i} = s")), sufficient7;
                4 * CARD {1, 8} < 9 [second] by (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH]);
              qed by SUBGOAL_THEN
                (parse_term "{a | a < 9 /\\ miller_rabin_pseudoprime a 9} = {1,8}")
                SUBST1_TAC, first, second;
            qed by REWRITE_TAC [], sufficient6;
          qed by CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV), sufficient5;
        qed by CONV_TAC NUM_REDUCE_CONV, sufficient4;
      qed by CONV_TAC EXPAND_CASES_CONV, sufficient3;
    end;
  qed by REWRITE_TAC [], sufficient2;
qed by MATCH_MP_TAC
  (MESON []
     (parse_term
        "!Q. (!n. ~Q n ==> P n) /\\ (!n. Q n ==> P n)\n        ==> !n. P n")), sufficient;
|miz}));;

let MILLER_RABIN_PSEUDOPRIME_BOUND = Miz3_inline.prove
 (`!n. ODD n /\ ~prime n /\ ~(n = 1)
       ==> CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= n DIV 4`,
  ("@binding:Examples/miller_rabin.ml:697:4:MILLER_RABIN_PSEUDOPRIME_BOUND:0", {miz|!(n:num). (ODD n /\ ~prime n /\ ~(n = 1)
==> CARD {a | a < n /\ miller_rabin_pseudoprime a n} <= n DIV 4)
proof
  let n be num;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP MILLER_RABIN_PSEUDOPRIME_BOUND_LT)) THEN ARITH_TAC);
|miz}));;

(* ========================================================================= *)
(* Projective coordinates, x = X / Z without y for Montgomery curves.        *)
(* ========================================================================= *)

needs "EC/montgomery.ml";;

(* ------------------------------------------------------------------------- *)
(* The representation is only relational as we throw away the y coordinate.  *)
(* ------------------------------------------------------------------------- *)

let montgomery_xz = define
 `(montgomery_xz (f:A ring) NONE (X,Z) <=>
        X IN ring_carrier f /\ Z IN ring_carrier f /\
        ~(X = ring_0 f) /\ Z = ring_0 f) /\
  (montgomery_xz f (SOME(x,y:A)) (X,Z) <=>
        X IN ring_carrier f /\ Z IN ring_carrier f /\
        ~(Z = ring_0 f) /\ ring_div f X Z = x)`;;

let MONTGOMERY_XZ_IN_CARRIER = Miz3_inline.prove
 (`!P X Z.
        montgomery_xz f P (X,Z)
        ==> X IN ring_carrier f /\ Z IN ring_carrier f`,
  ("@binding:EC/xzprojective.ml:19:4:MONTGOMERY_XZ_IN_CARRIER:0", {miz|parameter f be (?520877)ring;
forall P X Z.
    montgomery_xz f P (X,Z)
    ==> X IN ring_carrier f /\ Z IN ring_carrier f by SIMP_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; montgomery_xz];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* However, doubling and *differential* addition are calculable.             *)
(* ------------------------------------------------------------------------- *)

let montgomery_xzdouble = define
  `montgomery_xzdouble (f,a:A,b:A) (X,Z) =
        ring_pow f (ring_sub f (ring_pow f X 2) (ring_pow f Z 2)) 2,
        ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f X Z))
                   (ring_add f (ring_pow f X 2)
                   (ring_add f (ring_mul f a
                         (ring_mul f X Z)) (ring_pow f Z 2)))`;;

let montgomery_xzdiffadd = define
  `montgomery_xzdiffadd (f:A ring,a:A,b:A) (X,Z) (Xm,Zm) (Xn,Zn) =
        ring_mul f (ring_mul f (ring_of_num f 4) Z)
                   (ring_pow f (ring_sub f (ring_mul f Xm Xn)
                                           (ring_mul f Zm Zn)) 2),
        ring_mul f (ring_mul f (ring_of_num f 4) X)
                   (ring_pow f (ring_sub f (ring_mul f Xm Zn)
                                           (ring_mul f Xn Zm)) 2)`;;

let MONTGOMERY_XZDOUBLE = Miz3_inline.prove
 (`!f (a:A) b p q.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        montgomery_curve(f,a,b) p /\
        montgomery_xz f p q
        ==> montgomery_xz f (montgomery_add(f,a,b) p p)
                            (montgomery_xzdouble(f,a,b) q)`,
  ("@binding:EC/xzprojective.ml:46:4:MONTGOMERY_XZDOUBLE:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b) /\
montgomery_curve (f,a,b) p /\
montgomery_xz f p q
==> montgomery_xz f (montgomery_add (f,a,b) p p)
    (montgomery_xzdouble (f,a,b) q))
proof
  now [branch]
    let b a p1 p2 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume ~(ring_char f divides 2) [hyp2];
    assume a IN ring_carrier f [hyp3];
    assume b IN ring_carrier f [hyp4];
    assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [hyp5];
    assume p1 IN ring_carrier f [hyp6];
    assume p2 IN ring_carrier f [hyp7];
    assume ~(p1 = ring_0 f) [hyp8];
    assume p2 = ring_0 f [hyp9];
    thus ring_pow f (ring_sub f (ring_pow f p1 2) (ring_pow f p2 2)) 2 IN
    ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
  end;
  now [branch2]
    let b a p1 p2 be A;
    let f be (A)ring;
    assume field f [hyp10];
    assume ~(ring_char f divides 2) [hyp11];
    assume a IN ring_carrier f [hyp12];
    assume b IN ring_carrier f [hyp13];
    assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [hyp14];
    assume p1 IN ring_carrier f [hyp15];
    assume p2 IN ring_carrier f [hyp16];
    assume ~(p1 = ring_0 f) [hyp17];
    assume p2 = ring_0 f [hyp18];
    thus ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1 p2))
    (ring_add f (ring_pow f p1 2)
    (ring_add f (ring_mul f a (ring_mul f p1 p2)) (ring_pow f p2 2))) IN
    ring_carrier f by TRY RING_CARRIER_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
  end;
  now [branch3]
    let p2 p1 b a be A;
    let f be (A)ring;
    assume field f [hyp19];
    assume ~(ring_char f divides 2) [hyp20];
    assume a IN ring_carrier f [hyp21];
    assume b IN ring_carrier f [hyp22];
    assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [hyp23];
    assume p1 IN ring_carrier f [hyp24];
    assume p2 IN ring_carrier f [hyp25];
    assume ~(p1 = ring_0 f) [hyp26];
    assume p2 = ring_0 f [hyp27];
    assume ring_pow f (ring_sub f (ring_pow f p1 2) (ring_pow f p2 2)) 2 =
    ring_0 f [hyp28];
    thus false by FIELD_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28;
  end;
  now [branch4]
    let b a p1 p2 be A;
    let f be (A)ring;
    assume field f [hyp29];
    assume ~(ring_char f divides 2) [hyp30];
    assume a IN ring_carrier f [hyp31];
    assume b IN ring_carrier f [hyp32];
    assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [hyp33];
    assume p1 IN ring_carrier f [hyp34];
    assume p2 IN ring_carrier f [hyp35];
    assume ~(p1 = ring_0 f) [hyp36];
    assume p2 = ring_0 f [hyp37];
    thus ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1 p2))
    (ring_add f (ring_pow f p1 2)
    (ring_add f (ring_mul f a (ring_mul f p1 p2)) (ring_pow f p2 2))) =
    ring_0 f by FIELD_TAC, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35, hyp36, hyp37;
  end;
  now [branch5]
    let p1 b p2 a p1' p2' be A;
    let f be (A)ring;
    assume field f [hyp38];
    assume ~(ring_char f divides 2) [hyp39];
    assume a IN ring_carrier f [hyp40];
    assume b IN ring_carrier f [hyp41];
    assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [hyp42];
    assume p1 IN ring_carrier f [hyp43];
    assume p2 IN ring_carrier f [hyp44];
    assume ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp45];
    assume p1' IN ring_carrier f [hyp46];
    assume p2' IN ring_carrier f [hyp47];
    assume ~(p2' = ring_0 f) [hyp48];
    assume ring_div f p1' p2' = p1 [hyp49];
    thus montgomery_xz f
    (if ~(p2 = ring_0 f)
     then let l =
              ring_div f
              (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
              (ring_of_num f 1)))
              (ring_mul f (ring_of_num f 2) (ring_mul f b p2)) in
          let x3 =
              ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_mul f (ring_of_num f 2) p1) in
          let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
          SOME (x3,y3)
     else NONE)
    (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2,
     ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
     (ring_add f (ring_pow f p1' 2)
     (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))))
    proof
      montgomery_xz f
      (if p2 = ring_0 f
       then NONE
       else let l =
                ring_div f
                (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
                (ring_of_num f 1)))
                (ring_mul f (ring_of_num f 2) (ring_mul f b p2)) in
            let x3 =
                ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                (ring_mul f (ring_of_num f 2) p1) in
            let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
            SOME (x3,y3))
      (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2,
       ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
       (ring_add f (ring_pow f p1' 2)
       (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2)))) [sufficient4]
      proof
        cases;
        suppose p2 = ring_0 f [case_hyp];
          ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 IN
          ring_carrier f [branch6] by TRY RING_CARRIER_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp;
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) IN
          ring_carrier f [branch7] by TRY RING_CARRIER_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp;
          now [branch8]
            assume ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 =
            ring_0 f [hyp50];
            thus false by FIELD_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp, hyp50;
          end;
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) =
          ring_0 f [branch9] by FIELD_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp;
          ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 IN
          ring_carrier f /\
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) IN
          ring_carrier f /\
          ~(ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 =
            ring_0 f) /\
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) =
          ring_0 f [sufficient5] by REPEAT STRIP_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp, branch6, branch7, branch8, branch9;
          montgomery_xz f NONE
          (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2,
           ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
           (ring_add f (ring_pow f p1' 2)
           (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2)))) [reduced] by REWRITE_TAC [LET_DEF; LET_END_DEF; montgomery_xz], sufficient5;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(p2 = ring_0 f) [case_hyp2];
          ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 IN
          ring_carrier f [branch10] by TRY RING_CARRIER_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp2;
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) IN
          ring_carrier f [branch11] by TRY RING_CARRIER_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp2;
          now [branch12]
            assume ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
            (ring_add f (ring_pow f p1' 2)
            (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) =
            ring_0 f [hyp51];
            thus false
            proof
              now [sufficient7]
                let z'' z' z be A;
                assume z IN ring_carrier f [hyp52];
                assume z' IN ring_carrier f [hyp53];
                assume z'' IN ring_carrier f [hyp54];
                thus ~(ring_char f divides 4) by NOT_RING_CHAR_DIVIDES_TAC, hyp38, hyp39, hyp40, hyp41, hyp43, hyp44, hyp46, hyp47, hyp52, hyp53, hyp54;
              end;
            qed by FIELD_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp2, hyp51, sufficient7;
          end;
          ring_div f
          (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2)
          (ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2)))) =
          ring_sub f
          (ring_sub f
           (ring_mul f b
           (ring_pow f
            (ring_div f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
             (ring_of_num f 1)))
            (ring_mul f (ring_of_num f 2) (ring_mul f b p2)))
           2))
          a)
          (ring_mul f (ring_of_num f 2) p1) [branch13]
          proof
            now [sufficient8]
              let z''''' z'''' z''' z'' z' z be A;
              assume z IN ring_carrier f [hyp55];
              assume z' IN ring_carrier f [hyp56];
              assume z'' IN ring_carrier f [hyp57];
              assume z''' IN ring_carrier f [hyp58];
              assume z'''' IN ring_carrier f [hyp59];
              assume z''''' IN ring_carrier f [hyp60];
              thus ~(ring_char f divides 4) by NOT_RING_CHAR_DIVIDES_TAC, hyp38, hyp39, hyp40, hyp41, hyp43, hyp44, hyp46, hyp47, hyp55, hyp56, hyp57, hyp58, hyp59, hyp60;
            end;
          qed by FIELD_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp2, sufficient8;
          ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2 IN
          ring_carrier f /\
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) IN
          ring_carrier f /\
          ~(ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
            (ring_add f (ring_pow f p1' 2)
            (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2))) =
            ring_0 f) /\
          ring_div f
          (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2)
          (ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
          (ring_add f (ring_pow f p1' 2)
          (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2)))) =
          ring_sub f
          (ring_sub f
           (ring_mul f b
           (ring_pow f
            (ring_div f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
             (ring_of_num f 1)))
            (ring_mul f (ring_of_num f 2) (ring_mul f b p2)))
           2))
          a)
          (ring_mul f (ring_of_num f 2) p1) [sufficient6] by REPEAT STRIP_TAC, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, case_hyp2, branch10, branch11, branch12, branch13;
          montgomery_xz f
          (let l =
               ring_div f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
               (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b p2)) in
           let x3 =
               ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) p1) in
           let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
           SOME (x3,y3))
          (ring_pow f (ring_sub f (ring_pow f p1' 2) (ring_pow f p2' 2)) 2,
           ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f p1' p2'))
           (ring_add f (ring_pow f p1' 2)
           (ring_add f (ring_mul f a (ring_mul f p1' p2')) (ring_pow f p2' 2)))) [reduced2] by REWRITE_TAC [LET_DEF; LET_END_DEF; montgomery_xz], sufficient6;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by REWRITE_TAC [COND_SWAP], sufficient4;
  end;
  forall (f :(A)ring) a b.
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 2) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring) \/
             ring_pow (f :(A)ring) a 2 = ring_of_num (f :(A)ring) 4) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring) /\
           ~(p1 = ring_0 (f :(A)ring)) /\
           p2 = ring_0 (f :(A)ring)
           ==> ring_pow (f :(A)ring)
               (ring_sub (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
               (ring_pow (f :(A)ring) p2 2))
               2 IN
               ring_carrier (f :(A)ring) /\
               ring_mul (f :(A)ring)
               (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
               (ring_mul (f :(A)ring) p1 p2))
               (ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
               (ring_add (f :(A)ring)
                (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p2))
               (ring_pow (f :(A)ring) p2 2))) IN
               ring_carrier (f :(A)ring) /\
               ~(ring_pow (f :(A)ring)
                 (ring_sub (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
                 (ring_pow (f :(A)ring) p2 2))
                 2 =
                 ring_0 (f :(A)ring)) /\
               ring_mul (f :(A)ring)
               (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
               (ring_mul (f :(A)ring) p1 p2))
               (ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
               (ring_add (f :(A)ring)
                (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p2))
               (ring_pow (f :(A)ring) p2 2))) =
               ring_0 (f :(A)ring)) /\
      (forall p1 p2 p1' p2'.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 2) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring) \/
             ring_pow (f :(A)ring) a 2 = ring_of_num (f :(A)ring) 4) /\
           (p1 IN ring_carrier (f :(A)ring) /\
            p2 IN ring_carrier (f :(A)ring) /\
            ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
            ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
            (ring_add (f :(A)ring)
             (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
            p1)) /\
           p1' IN ring_carrier (f :(A)ring) /\
           p2' IN ring_carrier (f :(A)ring) /\
           ~(p2' = ring_0 (f :(A)ring)) /\
           ring_div (f :(A)ring) p1' p2' = p1
           ==> montgomery_xz (f :(A)ring)
               (if ~(p2 = ring_0 (f :(A)ring))
                then let l =
                         ring_div (f :(A)ring)
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 3)
                          (ring_pow (f :(A)ring) p1 2))
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring) a p1))
                         (ring_of_num (f :(A)ring) 1)))
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_mul (f :(A)ring) b p2)) in
                     let x3 =
                         ring_sub (f :(A)ring)
                         (ring_sub (f :(A)ring)
                          (ring_mul (f :(A)ring) b
                          (ring_pow (f :(A)ring) l 2))
                         a)
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         p1) in
                     let y3 =
                         ring_sub (f :(A)ring)
                         (ring_mul (f :(A)ring) l
                         (ring_sub (f :(A)ring) p1 x3))
                         p2 in
                     SOME (x3,y3)
                else NONE)
               (ring_pow (f :(A)ring)
                (ring_sub (f :(A)ring) (ring_pow (f :(A)ring) p1' 2)
                (ring_pow (f :(A)ring) p2' 2))
                2,
                ring_mul (f :(A)ring)
                (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
                (ring_mul (f :(A)ring) p1' p2'))
                (ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1' 2)
                (ring_add (f :(A)ring)
                 (ring_mul (f :(A)ring) a
                 (ring_mul (f :(A)ring) p1' p2'))
                (ring_pow (f :(A)ring) p2' 2))))) [sufficient3] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5;
  forall (f :(A)ring) a b.
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 2) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           montgomery_nonsingular ((f :(A)ring),a,b) /\
           montgomery_curve ((f :(A)ring),a,b) NONE /\
           montgomery_xz (f :(A)ring) NONE (p1,p2)
           ==> montgomery_xz (f :(A)ring)
               (montgomery_add ((f :(A)ring),a,b) NONE NONE)
               (montgomery_xzdouble ((f :(A)ring),a,b) (p1,p2))) /\
      (forall p1 p2 p1' p2'.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 2) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           montgomery_nonsingular ((f :(A)ring),a,b) /\
           montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2)) /\
           montgomery_xz (f :(A)ring) (SOME (p1,p2)) (p1',p2')
           ==> montgomery_xz (f :(A)ring)
               (montgomery_add ((f :(A)ring),a,b) (SOME (p1,p2))
               (SOME (p1,p2)))
               (montgomery_xzdouble ((f :(A)ring),a,b) (p1',p2'))) [sufficient2] by REWRITE_TAC
    [montgomery_curve;
    montgomery_add;
    montgomery_xz;
    GSYM DE_MORGAN_THM;
    montgomery_xzdouble;
    montgomery_nonsingular], sufficient3;
  forall (f :(A)ring) a b p q.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_nonsingular ((f :(A)ring),a,b) /\
      montgomery_curve ((f :(A)ring),a,b) p /\
      montgomery_xz (f :(A)ring) p q
      ==> montgomery_xz (f :(A)ring)
          (montgomery_add ((f :(A)ring),a,b) p p)
          (montgomery_xzdouble ((f :(A)ring),a,b) q) [sufficient] by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let MONTGOMERY_XZDIFFADD = Miz3_inline.prove
 (`!f (a:A) b p q pm qm pn qn.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        montgomery_curve(f,a,b) p /\
        montgomery_curve(f,a,b) pm /\
        montgomery_curve(f,a,b) pn /\
        montgomery_xz f p q /\
        montgomery_xz f pm qm /\
        montgomery_xz f pn qn /\
        ~(FST q = ring_0 f) /\ ~(SND q = ring_0 f) /\
        montgomery_add (f,a,b) pm (montgomery_neg (f,a,b) pn) = p
        ==> montgomery_xz f (montgomery_add(f,a,b) pm pn)
                            (montgomery_xzdiffadd(f,a,b) q qm qn)`,
  ("@binding:EC/xzprojective.ml:65:4:MONTGOMERY_XZDIFFADD:0", {miz|!f (a:A) b p q pm qm pn qn.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        montgomery_curve(f,a,b) p /\
        montgomery_curve(f,a,b) pm /\
        montgomery_curve(f,a,b) pn /\
        montgomery_xz f p q /\
        montgomery_xz f pm qm /\
        montgomery_xz f pn qn /\
        ~(FST q = ring_0 f) /\ ~(SND q = ring_0 f) /\
        montgomery_add (f,a,b) pm (montgomery_neg (f,a,b) pn) = p
        ==> montgomery_xz f (montgomery_add(f,a,b) pm pn)
                            (montgomery_xzdiffadd(f,a,b) q qm qn) by exec_tactic "REWRITE_TAC[FIELD_CHAR_NOT23] THEN REPEAT GEN_TAC THEN ASM_CASES_TAC\n   `p = montgomery_add (f,a:A,b) pm (montgomery_neg (f,a,b) pn)` THEN\n  ASM_REWRITE_TAC[] THEN POP_ASSUM(K ALL_TAC) THEN\n  W(fun (asl,w) -> MAP_EVERY (fun t -> SPEC_TAC(t,t)) (frees w)) THEN\n  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN\n  REWRITE_TAC[montgomery_curve; montgomery_add; montgomery_xz; montgomery_neg;\n    LET_DEF; LET_END_DEF; montgomery_xzdiffadd; montgomery_nonsingular] THEN\n  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN\n  REWRITE_TAC[COND_SWAP; option_DISTINCT; option_INJ; PAIR_EQ] THEN\n  REPEAT(COND_CASES_TAC THEN\n   ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; montgomery_add;\n                   LET_DEF; LET_END_DEF; montgomery_xz]) THEN\n  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN\n  FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC";
|miz}));;

let MONTGOMERY_XZDOUBLE_GROUP = Miz3_inline.prove
 (`!f (a:A) b p n q.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        p IN group_carrier (montgomery_group(f,a,b)) /\
        montgomery_xz f (group_pow (montgomery_group(f,a,b)) p n) q
        ==> montgomery_xz f (group_pow (montgomery_group(f,a,b)) p (2 * n))
                            (montgomery_xzdouble(f,a,b) q)`,
  ("@binding:EC/xzprojective.ml:95:4:MONTGOMERY_XZDOUBLE_GROUP:0", {miz|!(f:(A)ring) a b p n q. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b) /\
p IN group_carrier (montgomery_group (f,a,b)) /\
montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) q
==> montgomery_xz f (group_pow (montgomery_group (f,a,b)) p (2 * n))
    (montgomery_xzdouble (f,a,b) q))
proof
  let f be (A)ring;
  let a b be A;
  let p be (A#A)option;
  let n be num;
  let q be A#A;
  assume field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) /\
  p IN group_carrier (montgomery_group (f,a,b)) /\
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) q [hyp];
  field f [part] by MESON_TAC, hyp;
  ~(ring_char f = 2) [part2] by MESON_TAC, hyp;
  a IN ring_carrier f [part3] by MESON_TAC, hyp;
  b IN ring_carrier f [part4] by MESON_TAC, hyp;
  montgomery_nonsingular (f,a,b) [part5] by MESON_TAC, hyp;
  p IN group_carrier (montgomery_group (f,a,b)) [part6] by MESON_TAC, hyp;
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) q [part7] by MESON_TAC, hyp;
  group_pow (montgomery_group (f,a,b)) p n IN
  group_carrier (montgomery_group (f,a,b))
  ==> montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) [sufficient5] by (ASM_SIMP_TAC [MONTGOMERY_GROUP] THEN REWRITE_TAC [IN]), part, part2, part3, part4, part5, part6, part7;
  montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) [sufficient4] by FIRST_ASSUM
    ((o) ((o) MP_TAC (SPEC `n:num`)) (MATCH_MP GROUP_POW)), part, part2, part3, part4, part5, part6, part7, sufficient5;
  field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) /\
  montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) /\
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) q [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, sufficient4;
  montgomery_xz f
  (montgomery_add (f,a,b) (group_pow (montgomery_group (f,a,b)) p n)
  (group_pow (montgomery_group (f,a,b)) p n))
  (montgomery_xzdouble (f,a,b) q) [sufficient2] by MATCH_MP_TAC MONTGOMERY_XZDOUBLE, sufficient3;
  montgomery_xz f
  (group_mul (montgomery_group (f,a,b))
   (group_pow (montgomery_group (f,a,b)) p n)
  (group_pow (montgomery_group (f,a,b)) p n))
  (montgomery_xzdouble (f,a,b) q) [sufficient] by ASM_SIMP_TAC [MONTGOMERY_GROUP], part, part2, part3, part4, part5, part6, part7, sufficient2;
qed by ASM_SIMP_TAC [MULT_2; GROUP_POW_ADD], part, part2, part3, part4, part5, part6, part7, sufficient;
|miz}));;

let MONTGOMERY_XZDIFFADD_GROUP = Miz3_inline.prove
 (`!f (a:A) b p n q qm qn.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        ~(FST q = ring_0 f) /\ ~(SND q = ring_0 f) /\
        p IN group_carrier (montgomery_group(f,a,b)) /\
        montgomery_xz f p q /\
        montgomery_xz f (group_pow (montgomery_group(f,a,b)) p (n + 1)) qm /\
        montgomery_xz f (group_pow (montgomery_group(f,a,b)) p n) qn
        ==> montgomery_xz f (group_pow (montgomery_group(f,a,b)) p (2 * n + 1))
                            (montgomery_xzdiffadd(f,a,b) q qm qn)`,
  ("@binding:EC/xzprojective.ml:110:4:MONTGOMERY_XZDIFFADD_GROUP:0", {miz|!(f:(A)ring) a b p n q qm qn. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b) /\
~(FST q = ring_0 f) /\
~(SND q = ring_0 f) /\
p IN group_carrier (montgomery_group (f,a,b)) /\
montgomery_xz f p q /\
montgomery_xz f (group_pow (montgomery_group (f,a,b)) p (n + 1)) qm /\
montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) qn
==> montgomery_xz f
    (group_pow (montgomery_group (f,a,b)) p (2 * n + 1))
    (montgomery_xzdiffadd (f,a,b) q qm qn))
proof
  let f be (A)ring;
  let a b be A;
  let p be (A#A)option;
  let n be num;
  let q qm qn be A#A;
  assume field f /\
  ~(ring_char f = 2) /\
  ~(ring_char f = 3) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) /\
  ~(FST q = ring_0 f) /\
  ~(SND q = ring_0 f) /\
  p IN group_carrier (montgomery_group (f,a,b)) /\
  montgomery_xz f p q /\
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p (n + 1)) qm /\
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) qn [hyp];
  exists p'.
      field f /\
      ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      montgomery_nonsingular (f,a,b) /\
      montgomery_curve (f,a,b) p' /\
      montgomery_curve (f,a,b)
      (group_pow (montgomery_group (f,a,b)) p (SUC n)) /\
      montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) /\
      montgomery_xz f p' q /\
      montgomery_xz f (group_pow (montgomery_group (f,a,b)) p (SUC n)) qm /\
      montgomery_xz f (group_pow (montgomery_group (f,a,b)) p n) qn /\
      ~(FST q = ring_0 f) /\
      ~(SND q = ring_0 f) /\
      montgomery_add (f,a,b)
      (group_pow (montgomery_group (f,a,b)) p (SUC n))
      (montgomery_neg (f,a,b) (group_pow (montgomery_group (f,a,b)) p n)) =
      p' [sufficient6]
  proof
    take p;
    p IN group_carrier (montgomery_group (f,a,b)) /\
    group_pow (montgomery_group (f,a,b)) p n IN
    group_carrier (montgomery_group (f,a,b)) [sufficient14] by ASM_SIMP_TAC [GROUP_POW], hyp;
    group_mul (montgomery_group (f,a,b))
    (group_mul (montgomery_group (f,a,b)) p
    (group_pow (montgomery_group (f,a,b)) p n))
    (group_inv (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p n)) =
    p [sufficient13] by MATCH_MP_TAC
      (GROUP_RULE
         `group_mul G (group_mul G x y) (group_inv G y) = x`), sufficient14;
    p IN group_carrier (montgomery_group (f,a,b)) /\
    group_pow (montgomery_group (f,a,b)) p (1 + n) IN
    group_carrier (montgomery_group (f,a,b)) /\
    group_pow (montgomery_group (f,a,b)) p n IN
    group_carrier (montgomery_group (f,a,b)) /\
    group_mul (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p (1 + n))
    (group_inv (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p n)) =
    p [sufficient12] by ASM_SIMP_TAC [GROUP_POW; GROUP_POW_ADD; GROUP_POW_1], hyp, sufficient13;
    p IN group_carrier (montgomery_group (f,a,b)) /\
    group_pow (montgomery_group (f,a,b)) p (n + 1) IN
    group_carrier (montgomery_group (f,a,b)) /\
    group_pow (montgomery_group (f,a,b)) p n IN
    group_carrier (montgomery_group (f,a,b)) /\
    group_mul (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p (n + 1))
    (group_inv (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p n)) =
    p [sufficient11] by ONCE_REWRITE_TAC [ARITH_RULE `n + 1 = 1 + n`], sufficient12;
    group_carrier (montgomery_group (f,a,b)) p /\
    group_carrier (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p (n + 1)) /\
    group_carrier (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p n) /\
    group_mul (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p (n + 1))
    (group_inv (montgomery_group (f,a,b))
    (group_pow (montgomery_group (f,a,b)) p n)) =
    p [sufficient10] by ONCE_REWRITE_TAC
      [SET_RULE `group_carrier G x <=> x IN group_carrier G`], sufficient11;
    group_carrier (montgomery_group (f,a,b)) = montgomery_curve (f,a,b) /\
    group_id (montgomery_group (f,a,b)) = NONE /\
    group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
    group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b)
    ==> montgomery_curve (f,a,b) p /\
        montgomery_curve (f,a,b)
        (group_pow (montgomery_group (f,a,b)) p (n + 1)) /\
        montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) /\
        montgomery_add (f,a,b)
        (group_pow (montgomery_group (f,a,b)) p (n + 1))
        (montgomery_neg (f,a,b) (group_pow (montgomery_group (f,a,b)) p n)) =
        p [sufficient9] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), hyp, sufficient10;
    (field f /\
     ~(ring_char f = 2) /\
     a IN ring_carrier f /\
     b IN ring_carrier f /\
     montgomery_nonsingular (f,a,b)
     ==> group_carrier (montgomery_group (f,a,b)) =
         montgomery_curve (f,a,b) /\
         group_id (montgomery_group (f,a,b)) = NONE /\
         group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
         group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b))
    ==> montgomery_curve (f,a,b) p /\
        montgomery_curve (f,a,b)
        (group_pow (montgomery_group (f,a,b)) p (n + 1)) /\
        montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) /\
        montgomery_add (f,a,b)
        (group_pow (montgomery_group (f,a,b)) p (n + 1))
        (montgomery_neg (f,a,b) (group_pow (montgomery_group (f,a,b)) p n)) =
        p [sufficient8] by ASM_REWRITE_TAC [], hyp, sufficient9;
    montgomery_curve (f,a,b) p /\
    montgomery_curve (f,a,b)
    (group_pow (montgomery_group (f,a,b)) p (n + 1)) /\
    montgomery_curve (f,a,b) (group_pow (montgomery_group (f,a,b)) p n) /\
    montgomery_add (f,a,b) (group_pow (montgomery_group (f,a,b)) p (n + 1))
    (montgomery_neg (f,a,b) (group_pow (montgomery_group (f,a,b)) p n)) =
    p [sufficient7] by MP_TAC
      (SPECL [`f:A ring`; `a:A`; `b:A`]
         MONTGOMERY_GROUP), hyp, sufficient8;
  qed by ASM_REWRITE_TAC [ADD1], hyp, sufficient7;
  montgomery_xz f
  (montgomery_add (f,a,b)
   (group_pow (montgomery_group (f,a,b)) p (SUC n))
  (group_pow (montgomery_group (f,a,b)) p n))
  (montgomery_xzdiffadd (f,a,b) q qm qn) [sufficient5] by MATCH_MP_TAC MONTGOMERY_XZDIFFADD, sufficient6;
  group_carrier (montgomery_group (f,a,b)) = montgomery_curve (f,a,b) /\
  group_id (montgomery_group (f,a,b)) = NONE /\
  group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
  group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b)
  ==> montgomery_xz f
      (group_mul (montgomery_group (f,a,b))
       (group_pow (montgomery_group (f,a,b)) p (SUC n))
      (group_pow (montgomery_group (f,a,b)) p n))
      (montgomery_xzdiffadd (f,a,b) q qm qn) [sufficient4] by DISCH_THEN ((o) ((o) SUBST1_TAC last) CONJUNCTS), hyp, sufficient5;
  (field f /\
   ~(ring_char f = 2) /\
   a IN ring_carrier f /\
   b IN ring_carrier f /\
   montgomery_nonsingular (f,a,b)
   ==> group_carrier (montgomery_group (f,a,b)) =
       montgomery_curve (f,a,b) /\
       group_id (montgomery_group (f,a,b)) = NONE /\
       group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
       group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b))
  ==> montgomery_xz f
      (group_mul (montgomery_group (f,a,b))
       (group_pow (montgomery_group (f,a,b)) p (SUC n))
      (group_pow (montgomery_group (f,a,b)) p n))
      (montgomery_xzdiffadd (f,a,b) q qm qn) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  montgomery_xz f
  (group_mul (montgomery_group (f,a,b))
   (group_pow (montgomery_group (f,a,b)) p (SUC n))
  (group_pow (montgomery_group (f,a,b)) p n))
  (montgomery_xzdiffadd (f,a,b) q qm qn) [sufficient2] by MP_TAC
    (SPECL [`f:A ring`; `a:A`; `b:A`]
       MONTGOMERY_GROUP), hyp, sufficient3;
  montgomery_xz f (group_pow (montgomery_group (f,a,b)) p (SUC n + n))
  (montgomery_xzdiffadd (f,a,b) q qm qn) [sufficient] by ASM_SIMP_TAC [GROUP_POW_ADD], hyp, sufficient2;
qed by REWRITE_TAC [ARITH_RULE `2 * n + 1 = SUC n + n`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A functional X coordinate mapping as used in the x25519 functions.        *)
(* ------------------------------------------------------------------------- *)

let montgomery_xmap = define
 `montgomery_xmap (f:A ring) NONE = ring_0 f /\
  montgomery_xmap f (SOME(x:A,y:A)) = x`;;

let MONTGOMERY_XZ_XMAP = Miz3_inline.prove
 (`!(f:A ring) P X.
        field f /\ X IN ring_carrier f /\ ~(X = ring_0 f)
        ==> (montgomery_xz f P (X,ring_1 f) <=> montgomery_xmap f P = X)`,
  ("@binding:EC/xzprojective.ml:145:4:MONTGOMERY_XZ_XMAP:0", {miz|!(f:(A)ring) P X. (field f /\ X IN ring_carrier f /\ ~(X = ring_0 f)
==> (montgomery_xz f P (X,ring_1 f) <=> montgomery_xmap f P = X))
proof
  forall (f :(A)ring) p1 X.
      field (f :(A)ring) /\
      X IN ring_carrier (f :(A)ring) /\
      ~(X = ring_0 (f :(A)ring))
      ==> (ring_div (f :(A)ring) X (ring_1 (f :(A)ring)) = p1 <=> p1 = X) [sufficient2] by (SIMP_TAC [ring_div; RING_INV_1; RING_MUL_RID] THEN MESON_TAC []);
  forall (f :(A)ring).
      (forall X.
           field (f :(A)ring) /\
           X IN ring_carrier (f :(A)ring) /\
           ~(X = ring_0 (f :(A)ring))
           ==> (montgomery_xz (f :(A)ring) NONE (X,ring_1 (f :(A)ring)) <=>
                montgomery_xmap (f :(A)ring) NONE = X)) /\
      (forall p1 p2 X.
           field (f :(A)ring) /\
           X IN ring_carrier (f :(A)ring) /\
           ~(X = ring_0 (f :(A)ring))
           ==> (montgomery_xz (f :(A)ring) (SOME (p1,p2))
                (X,ring_1 (f :(A)ring)) <=>
                montgomery_xmap (f :(A)ring) (SOME (p1,p2)) = X)) [sufficient] by SIMP_TAC [montgomery_xz; montgomery_xmap; FIELD_NONTRIVIAL; RING_1], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let MONTGOMERY_XMAP_EQ_0 = Miz3_inline.prove
 (`!(f:A ring) a b P.
      field f /\ ~(ring_char f = 2) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular (f,a,b) /\
      P IN group_carrier(montgomery_group(f,a,b))
      ==> (montgomery_xmap f P = ring_0 f <=>
           P = NONE \/ P = SOME(ring_0 f,ring_0 f))`,
  ("@binding:EC/xzprojective.ml:153:4:MONTGOMERY_XMAP_EQ_0:0", {miz|!(f:(A)ring) a b P. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b) /\
P IN group_carrier (montgomery_group (f,a,b))
==> (montgomery_xmap f P = ring_0 f <=>
     P = NONE \/ P = SOME (ring_0 f,ring_0 f)))
proof
  now [sufficient4]
    let a b x y be A;
    let f be (A)ring;
    thus field f
    ==> ~(ring_char f = 2)
    ==> a IN ring_carrier f
    ==> b IN ring_carrier f
    ==> montgomery_nonsingular (f,a,b)
    ==> SOME (x,y) IN montgomery_curve (f,a,b)
    ==> (x = ring_0 f <=> x = ring_0 f /\ y = ring_0 f)
    proof
      assume field f [hyp];
      assume ~(ring_char f = 2) [hyp2];
      assume a IN ring_carrier f [hyp3];
      assume b IN ring_carrier f [hyp4];
      assume montgomery_nonsingular (f,a,b) [hyp5];
      montgomery_curve (f,a,b) (SOME (x,y))
      ==> (x = ring_0 f <=> x = ring_0 f /\ y = ring_0 f) [sufficient5]
      proof
        cases;
        suppose x = ring_0 f [case_hyp];
          now [sufficient8]
            assume ring_0 f IN ring_carrier f [hyp6];
            assume y IN ring_carrier f [hyp7];
            thus ring_mul f b (ring_pow f y 2) =
            ring_add f (ring_pow f (ring_0 f) 3)
            (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
            ==> y = ring_0 f
            proof
              ~(b = ring_0 f)
              ==> ring_mul f b (ring_pow f y 2) =
                  ring_add f (ring_pow f (ring_0 f) 3)
                  (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
              ==> y = ring_0 f [sufficient10] by FIELD_TAC, hyp, hyp3, hyp4, case_hyp, hyp6, hyp7;
              ~(b = ring_0 f)
              ==> ring_mul f b (ring_pow f y 2) =
                  ring_add f (ring_pow f (ring_0 f) 3)
                  (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
              ==> y = ring_0 f [sufficient9] by FIRST_X_ASSUM ((o) (K ALL_TAC) (check ((o) is_neg concl))), hyp, hyp2, hyp3, hyp4, case_hyp, hyp6, hyp7, sufficient10;
            qed by FIRST_X_ASSUM
              ((o) ((o) MP_TAC CONJUNCT1) (GEN_REWRITE_RULE I [montgomery_nonsingular])), hyp, hyp2, hyp3, hyp4, hyp5, case_hyp, hyp6, hyp7, sufficient9;
          end;
          ring_0 f IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_mul f b (ring_pow f y 2) =
          ring_add f (ring_pow f (ring_0 f) 3)
          (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
          ==> y = ring_0 f [sufficient7] by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, case_hyp, sufficient8;
          montgomery_curve (f,a,b) (SOME (ring_0 f,y)) ==> y = ring_0 f [sufficient6] by REWRITE_TAC [montgomery_curve], sufficient7;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, case_hyp, sufficient6;
        suppose ~(x = ring_0 f) [case_hyp2];
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, case_hyp2;
      end;
    qed by REWRITE_TAC [IN], sufficient5;
  end;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring)
      ==> ~(ring_char (f :(A)ring) = 2)
      ==> a IN ring_carrier (f :(A)ring)
      ==> b IN ring_carrier (f :(A)ring)
      ==> montgomery_nonsingular ((f :(A)ring),a,b)
      ==> SOME (p1,p2) IN montgomery_curve ((f :(A)ring),a,b)
      ==> (p1 = ring_0 (f :(A)ring) <=>
           p1 = ring_0 (f :(A)ring) /\ p2 = ring_0 (f :(A)ring)) [sufficient3] by MAP_EVERY X_GEN_TAC
    [`f:A ring`;
    `a:A`;
    `b:A`;
    `x:A`;
    `y:A`], sufficient4;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_nonsingular ((f :(A)ring),a,b) /\
      SOME (p1,p2) IN group_carrier (montgomery_group ((f :(A)ring),a,b))
      ==> (p1 = ring_0 (f :(A)ring) <=>
           p1 = ring_0 (f :(A)ring) /\ p2 = ring_0 (f :(A)ring)) [sufficient2] by SIMP_TAC [IMP_CONJ; MONTGOMERY_GROUP], sufficient3;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_nonsingular ((f :(A)ring),a,b) /\
      SOME (p1,p2) IN group_carrier (montgomery_group ((f :(A)ring),a,b))
      ==> (p1 = ring_0 (f :(A)ring) <=>
           SOME (p1,p2) = NONE \/
           SOME (p1,p2) = SOME (ring_0 (f :(A)ring),ring_0 (f :(A)ring))) [sufficient] by REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; montgomery_xmap], sufficient;
|miz}));;

let MONTGOMERY_XMAP_EQ_0_POW = Miz3_inline.prove
 (`!(f:A ring) a b P n.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular (f,a,b) /\
        P IN group_carrier(montgomery_group(f,a,b)) /\
        montgomery_xmap f P = ring_0 f
        ==> montgomery_xmap f (group_pow (montgomery_group(f,a,b)) P n) =
            ring_0 f`,
  ("@binding:EC/xzprojective.ml:174:4:MONTGOMERY_XMAP_EQ_0_POW:0", {miz|!(f:(A)ring) a b P n. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b) /\
P IN group_carrier (montgomery_group (f,a,b)) /\
montgomery_xmap f P = ring_0 f
==> montgomery_xmap f (group_pow (montgomery_group (f,a,b)) P n) =
    ring_0 f)
proof
  let f be (A)ring;
  let a b be A;
  let P be (A#A)option;
  let n be num;
  now [sufficient]
    assume field f [hyp];
    assume ~(ring_char f = 2) [hyp2];
    assume a IN ring_carrier f [hyp3];
    assume b IN ring_carrier f [hyp4];
    assume montgomery_nonsingular (f,a,b) [hyp5];
    assume P IN group_carrier (montgomery_group (f,a,b)) [hyp6];
    thus montgomery_xmap f P = ring_0 f
    ==> montgomery_xmap f (group_pow (montgomery_group (f,a,b)) P n) =
        ring_0 f
    proof
      now [first]
        assume P = NONE [hyp7];
        thus group_pow (montgomery_group (f,a,b)) P n = NONE \/
        group_pow (montgomery_group (f,a,b)) P n = SOME (ring_0 f,ring_0 f)
        proof
          group_pow (montgomery_group (f,a,b))
          (group_id (montgomery_group (f,a,b)))
          n =
          group_id (montgomery_group (f,a,b))
          ==> group_pow (montgomery_group (f,a,b)) NONE n = NONE [sufficient7] by ASM_SIMP_TAC [MONTGOMERY_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
          group_pow (montgomery_group (f,a,b)) NONE n = NONE [sufficient6] by W
            ((o)
               ((o)
                  ((o)
                     ((o)
                        ((o) MP_TAC
                           (PART_MATCH ((o) ((o) rator rator) lhand) GROUP_POW_ID))
                        rator) rator) lhand) snd), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient7;
          group_pow (montgomery_group (f,a,b)) NONE n = NONE \/
          group_pow (montgomery_group (f,a,b)) NONE n = SOME (ring_0 f,ring_0 f) [sufficient5] by DISJ1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient6;
        qed by ASM_SIMP_TAC [GROUP_POW_MONTGOMERY_TORSION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient5;
      end;
      now [second]
        assume P = SOME (ring_0 f,ring_0 f) [hyp8];
        thus group_pow (montgomery_group (f,a,b)) P n = NONE \/
        group_pow (montgomery_group (f,a,b)) P n = SOME (ring_0 f,ring_0 f) by (ASM_SIMP_TAC [GROUP_POW_MONTGOMERY_TORSION] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp8;
      end;
      P = NONE \/ P = SOME (ring_0 f,ring_0 f)
      ==> group_pow (montgomery_group (f,a,b)) P n = NONE \/
          group_pow (montgomery_group (f,a,b)) P n = SOME (ring_0 f,ring_0 f) [sufficient4] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
      (forall P.
           P IN group_carrier (montgomery_group (f,a,b))
           ==> (montgomery_xmap f P = ring_0 f <=>
                P = NONE \/ P = SOME (ring_0 f,ring_0 f)))
      ==> P = NONE \/ P = SOME (ring_0 f,ring_0 f)
      ==> group_pow (montgomery_group (f,a,b)) P n = NONE \/
          group_pow (montgomery_group (f,a,b)) P n = SOME (ring_0 f,ring_0 f) [sufficient3] by DISCH_THEN (K ALL_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient4;
      (forall P.
           field f /\
           ~(ring_char f = 2) /\
           a IN ring_carrier f /\
           b IN ring_carrier f /\
           montgomery_nonsingular (f,a,b) /\
           P IN group_carrier (montgomery_group (f,a,b))
           ==> (montgomery_xmap f P = ring_0 f <=>
                P = NONE \/ P = SOME (ring_0 f,ring_0 f)))
      ==> montgomery_xmap f P = ring_0 f
      ==> montgomery_xmap f (group_pow (montgomery_group (f,a,b)) P n) =
          ring_0 f [sufficient2] by ASM_SIMP_TAC [GROUP_POW], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
    qed by MP_TAC
      (ISPECL [`f:A ring`; `a:A`; `b:A`]
         MONTGOMERY_XMAP_EQ_0), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The y coordinate can be recovered from any nondegenerate addition (e.g.   *)
(* differential) where we know the y coordinate of one of the addends. This  *)
(* formula is from Okeya and Sakurai's paper in CHES 2001 (LNCS 2162, p129). *)
(*                                                                           *)
(* Suppose (x1,y1) + (x,y) = (x2,y2). Then                                   *)
(* y1 = ((x1 * x + 1) * (x1 + x + 2 * A) - 2 * A - (x1 - x)^2 * x2) /        *)
(*      (2 * B * y)                                                          *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_ADD_YRECOVERY = Miz3_inline.prove
 (`!f a (b:A) x y x1 y1 x2 y2.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        montgomery_curve (f,a,b) (SOME(x,y)) /\ ~(y = ring_0 f) /\
        montgomery_curve (f,a,b) (SOME(x1,y1)) /\
        montgomery_add(f,a,b) (SOME(x,y)) (SOME(x1,y1)) = SOME(x2,y2)
        ==> y1 = ring_div f
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
                    (ring_add f x1
                      (ring_add f x (ring_mul f (ring_of_num f 2) a))))
                      (ring_mul f (ring_of_num f 2) a))
                     (ring_mul f (ring_pow f (ring_sub f x1 x) 2) x2))
                  (ring_mul f (ring_of_num f 2) (ring_mul f b y))`,
  ("@binding:EC/xzprojective.ml:203:4:MONTGOMERY_ADD_YRECOVERY:0", {miz|!(f :(A)ring) a b x y x1 y1 x2 y2.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    ~(b = ring_0 (f :(A)ring)) /\
    montgomery_curve ((f :(A)ring),a,b) (SOME (x,y)) /\
    ~(y = ring_0 (f :(A)ring)) /\
    montgomery_curve ((f :(A)ring),a,b) (SOME (x1,y1)) /\
    montgomery_add ((f :(A)ring),a,b) (SOME (x,y)) (SOME (x1,y1)) =
    SOME (x2,y2)
    ==> y1 =
        ring_div (f :(A)ring)
        (ring_sub (f :(A)ring)
         (ring_sub (f :(A)ring)
          (ring_mul (f :(A)ring)
           (ring_add (f :(A)ring) (ring_mul (f :(A)ring) x1 x)
           (ring_1 (f :(A)ring)))
          (ring_add (f :(A)ring) x1
          (ring_add (f :(A)ring) x
          (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))))
         (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))
        (ring_mul (f :(A)ring)
         (ring_pow (f :(A)ring) (ring_sub (f :(A)ring) x1 x) 2)
        x2))
        (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
        (ring_mul (f :(A)ring) b y)) [1]
proof
  !y2 y1 a x1 x x2 b y (f :(A)ring).
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      montgomery_curve ((f :(A)ring),a,b) (SOME (x,y)) /\
      ~(y = ring_0 (f :(A)ring)) /\
      montgomery_curve ((f :(A)ring),a,b) (SOME (x1,y1)) /\
      montgomery_add ((f :(A)ring),a,b) (SOME (x,y)) (SOME (x1,y1)) =
      SOME (x2,y2)
      ==> y1 =
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring)
           (ring_sub (f :(A)ring)
            (ring_mul (f :(A)ring)
             (ring_add (f :(A)ring) (ring_mul (f :(A)ring) x1 x)
             (ring_1 (f :(A)ring)))
            (ring_add (f :(A)ring) x1
            (ring_add (f :(A)ring) x
            (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))))
           (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))
          (ring_mul (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_sub (f :(A)ring) x1 x) 2)
          x2))
          (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
          (ring_mul (f :(A)ring) b y)) [2]
  proof
    let y2 y1 a x1 x x2 b y be A;
    let f be (A)ring;
    y = y1 /\ ~(y = ring_0 f)
    ==> x = x1
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    SOME
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f
    (ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
    2))
    a)
    (ring_mul f (ring_of_num f 2) x1),
    ring_sub f
    (ring_mul f
    (ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
    (ring_sub f x1
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f
    (ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
    2))
    a)
    (ring_mul f (ring_of_num f 2) x1))))
    y1) =
    SOME (x2,y2)
    ==> y1 =
    ring_div f
    (ring_sub f
    (ring_sub f
    (ring_mul f (ring_add f (ring_mul f x1 x1) (ring_1 f))
    (ring_add f x1 (ring_add f x1 (ring_mul f (ring_of_num f 2) a))))
    (ring_mul f (ring_of_num f 2) a))
    (ring_mul f (ring_pow f (ring_sub f x1 x1) 2) x2))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) [3]
    proof
      assume y = y1 /\ ~(y = ring_0 f) [4];
      assume x = x1 [5];
      ring_sub f
      (ring_mul f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
        (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
        (ring_of_num f 1)))
       (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
      (ring_sub f x1
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
          (ring_of_num f 1)))
         (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
        2))
       a)
      (ring_mul f (ring_of_num f 2) x1))))
      y1 =
      y2
      ==> ring_sub f
          (ring_sub f
           (ring_mul f b
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_add f
              (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
             (ring_of_num f 1)))
            (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
           2))
          a)
          (ring_mul f (ring_of_num f 2) x1) =
          x2
      ==> ring_mul f b (ring_pow f y1 2) =
          ring_add f (ring_pow f x1 3)
          (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> ~(b = ring_0 f)
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> y1 =
          ring_div f
          (ring_sub f
           (ring_sub f
            (ring_mul f (ring_add f (ring_mul f x1 x1) (ring_1 f))
            (ring_add f x1
            (ring_add f x1 (ring_mul f (ring_of_num f 2) a))))
           (ring_mul f (ring_of_num f 2) a))
          (ring_mul f (ring_pow f (ring_sub f x1 x1) 2) x2))
          (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) [6]
      proof
        assume ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                 (ring_of_num f 1)))
                (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
               (ring_sub f x1
               (ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_pow f
                  (ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_add f
                    (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                   (ring_of_num f 1)))
                  (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
                 2))
                a)
               (ring_mul f (ring_of_num f 2) x1))))
               y1 =
               y2 [7];
        assume ring_sub f
               (ring_sub f
                (ring_mul f b
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_add f
                   (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                  (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
                2))
               a)
               (ring_mul f (ring_of_num f 2) x1) =
               x2 [8];
        assume ring_mul f b (ring_pow f y1 2) =
               ring_add f (ring_pow f x1 3)
               (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [9];
        assume y1 IN ring_carrier f [10];
        assume x1 IN ring_carrier f [11];
        assume ~(b = ring_0 f) [12];
        assume b IN ring_carrier f [13];
        assume a IN ring_carrier f [14];
        assume ~num_divides (ring_char f) 2 [15];
        assume field f [16];
        y1 =
        ring_div f
        (ring_sub f
         (ring_sub f
          (ring_mul f (ring_add f (ring_mul f x1 x1) (ring_1 f))
          (ring_add f x1
          (ring_add f x1 (ring_mul f (ring_of_num f 2) a))))
         (ring_mul f (ring_of_num f 2) a))
        (ring_mul f (ring_pow f (ring_sub f x1 x1) 2)
        (ring_sub f
         (ring_sub f
          (ring_mul f b
          (ring_pow f
           (ring_div f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_add f
             (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
            (ring_of_num f 1)))
           (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
          2))
         a)
        (ring_mul f (ring_of_num f 2) x1))))
        (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),5,4,16,15,14,13,12,11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),5,4,16,15,14,13,12,11,10,9,8,7,17;
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_mul f b (ring_pow f y1 2) =
       ring_add f (ring_pow f x1 3)
       (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_mul f b (ring_pow f y1 2) =
       ring_add f (ring_pow f x1 3)
       (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
      ring_sub f
      (ring_sub f
       (ring_mul f b
       (ring_pow f
        (ring_div f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
         (ring_of_num f 1)))
        (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
       2))
      a)
      (ring_mul f (ring_of_num f 2) x1) =
      x2 /\
      ring_sub f
      (ring_mul f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
        (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
        (ring_of_num f 1)))
       (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
      (ring_sub f x1
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
          (ring_of_num f 1)))
         (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
        2))
       a)
      (ring_mul f (ring_of_num f 2) x1))))
      y1 =
      y2
      ==> y1 =
          ring_div f
          (ring_sub f
           (ring_sub f
            (ring_mul f (ring_add f (ring_mul f x1 x1) (ring_1 f))
            (ring_add f x1
            (ring_add f x1 (ring_mul f (ring_of_num f 2) a))))
           (ring_mul f (ring_of_num f 2) a))
          (ring_mul f (ring_pow f (ring_sub f x1 x1) 2) x2))
          (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [option_INJ; PAIR_EQ]),5,4,18;
    ~(x = x1)
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    (x IN ring_carrier f /\
    y IN ring_carrier f /\
    ring_mul f b (ring_pow f y 2) =
    ring_add f (ring_pow f x 3)
    (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
    ~(y = ring_0 f) /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    SOME
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
    a)
    (ring_add f x x1),
    ring_sub f
    (ring_mul f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
    (ring_sub f x
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
    a)
    (ring_add f x x1))))
    y) =
    SOME (x2,y2)
    ==> y1 =
    ring_div f
    (ring_sub f
    (ring_sub f
    (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
    (ring_add f x1 (ring_add f x (ring_mul f (ring_of_num f 2) a))))
    (ring_mul f (ring_of_num f 2) a))
    (ring_mul f (ring_pow f (ring_sub f x1 x) 2) x2))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y)) [19]
    proof
      assume ~(x = x1) [20];
      ring_sub f
      (ring_mul f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
      (ring_sub f x
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
       a)
      (ring_add f x x1))))
      y =
      y2
      ==> ring_sub f
          (ring_sub f
           (ring_mul f b
           (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
           2))
          a)
          (ring_add f x x1) =
          x2
      ==> ring_mul f b (ring_pow f y1 2) =
          ring_add f (ring_pow f x1 3)
          (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> ~(y = ring_0 f)
      ==> ring_mul f b (ring_pow f y 2) =
          ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a (ring_pow f x 2)) x)
      ==> y IN ring_carrier f
      ==> x IN ring_carrier f
      ==> ~(b = ring_0 f)
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> y1 =
          ring_div f
          (ring_sub f
           (ring_sub f
            (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
            (ring_add f x1
            (ring_add f x (ring_mul f (ring_of_num f 2) a))))
           (ring_mul f (ring_of_num f 2) a))
          (ring_mul f (ring_pow f (ring_sub f x1 x) 2) x2))
          (ring_mul f (ring_of_num f 2) (ring_mul f b y)) [21]
      proof
        assume ring_sub f
               (ring_mul f
                (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
               (ring_sub f x
               (ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_pow f
                  (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                 2))
                a)
               (ring_add f x x1))))
               y =
               y2 [22];
        assume ring_sub f
               (ring_sub f
                (ring_mul f b
                (ring_pow f
                 (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                2))
               a)
               (ring_add f x x1) =
               x2 [23];
        assume ring_mul f b (ring_pow f y1 2) =
               ring_add f (ring_pow f x1 3)
               (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [24];
        assume y1 IN ring_carrier f [25];
        assume x1 IN ring_carrier f [26];
        assume ~(y = ring_0 f) [27];
        assume ring_mul f b (ring_pow f y 2) =
               ring_add f (ring_pow f x 3)
               (ring_add f (ring_mul f a (ring_pow f x 2)) x) [28];
        assume y IN ring_carrier f [29];
        assume x IN ring_carrier f [30];
        assume ~(b = ring_0 f) [31];
        assume b IN ring_carrier f [32];
        assume a IN ring_carrier f [33];
        assume ~num_divides (ring_char f) 2 [34];
        assume field f [35];
        y1 =
        ring_div f
        (ring_sub f
         (ring_sub f
          (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
          (ring_add f x1
          (ring_add f x (ring_mul f (ring_of_num f 2) a))))
         (ring_mul f (ring_of_num f 2) a))
        (ring_mul f (ring_pow f (ring_sub f x1 x) 2)
        (ring_sub f
         (ring_sub f
          (ring_mul f b
          (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
          2))
         a)
        (ring_add f x x1))))
        (ring_mul f (ring_of_num f 2) (ring_mul f b y)) [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),20,35,34,33,32,31,30,29,28,27,26,25,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),20,35,34,33,32,31,30,29,28,27,26,25,24,23,22,36;
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x IN ring_carrier f /\
       y IN ring_carrier f /\
       ring_mul f b (ring_pow f y 2) =
       ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
      ~(y = ring_0 f) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_mul f b (ring_pow f y1 2) =
       ring_add f (ring_pow f x1 3)
       (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
      ring_sub f
      (ring_sub f
       (ring_mul f b
       (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
      a)
      (ring_add f x x1) =
      x2 /\
      ring_sub f
      (ring_mul f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
      (ring_sub f x
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
       a)
      (ring_add f x x1))))
      y =
      y2
      ==> y1 =
          ring_div f
          (ring_sub f
           (ring_sub f
            (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
            (ring_add f x1
            (ring_add f x (ring_mul f (ring_of_num f 2) a))))
           (ring_mul f (ring_of_num f 2) a))
          (ring_mul f (ring_pow f (ring_sub f x1 x) 2) x2))
          (ring_mul f (ring_of_num f 2) (ring_mul f b y)) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),20,21;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [option_INJ; PAIR_EQ]),20,37;
    field f /\
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    (x IN ring_carrier f /\
    y IN ring_carrier f /\
    ring_mul f b (ring_pow f y 2) =
    ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
    ~(y = ring_0 f) /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    (if x = x1
     then if y = y1 /\ ~(y = ring_0 f)
     then SOME
     (ring_sub f
      (ring_sub f
       (ring_mul f b
       (ring_pow f
        (ring_div f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
         (ring_of_num f 1)))
        (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
       2))
      a)
      (ring_mul f (ring_of_num f 2) x),
      ring_sub f
      (ring_mul f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
        (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
        (ring_of_num f 1)))
       (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
      (ring_sub f x
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
          (ring_of_num f 1)))
         (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
        2))
       a)
      (ring_mul f (ring_of_num f 2) x))))
      y)
     else NONE
     else SOME
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
    a)
    (ring_add f x x1),
    ring_sub f
    (ring_mul f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
    (ring_sub f x
    (ring_sub f
    (ring_sub f
    (ring_mul f b
    (ring_pow f (ring_div f (ring_sub f y1 y) (ring_sub f x1 x)) 2))
    a)
    (ring_add f x x1))))
    y)) =
    SOME (x2,y2)
    ==> y1 =
    ring_div f
    (ring_sub f
    (ring_sub f
    (ring_mul f (ring_add f (ring_mul f x1 x) (ring_1 f))
    (ring_add f x1 (ring_add f x (ring_mul f (ring_of_num f 2) a))))
    (ring_mul f (ring_of_num f 2) a))
    (ring_mul f (ring_pow f (ring_sub f x1 x) 2) x2))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y)) [38]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [option_DISTINCT]))),3,19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [montgomery_curve; montgomery_add; LET_DEF; LET_END_DEF]),38;
  !(f :(A)ring) a b x y x1 y1 x2 y2.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      montgomery_curve ((f :(A)ring),a,b) (SOME (x,y)) /\
      ~(y = ring_0 (f :(A)ring)) /\
      montgomery_curve ((f :(A)ring),a,b) (SOME (x1,y1)) /\
      montgomery_add ((f :(A)ring),a,b) (SOME (x,y)) (SOME (x1,y1)) =
      SOME (x2,y2)
      ==> y1 =
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring)
           (ring_sub (f :(A)ring)
            (ring_mul (f :(A)ring)
             (ring_add (f :(A)ring) (ring_mul (f :(A)ring) x1 x)
             (ring_1 (f :(A)ring)))
            (ring_add (f :(A)ring) x1
            (ring_add (f :(A)ring) x
            (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))))
           (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2) a))
          (ring_mul (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_sub (f :(A)ring) x1 x) 2)
          x2))
          (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
          (ring_mul (f :(A)ring) b y)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT2]),39;
|miz}));;

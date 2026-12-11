needs "Tutorial/Vectors.ml";;

let points =
[((0, -1), (0, -1), (2, 0)); ((0, -1), (0, 0), (2, 0));
 ((0, -1), (0, 1), (2, 0)); ((0, -1), (2, 0), (0, -1));
 ((0, -1), (2, 0), (0, 0)); ((0, -1), (2, 0), (0, 1));
 ((0, 0), (0, -1), (2, 0)); ((0, 0), (0, 0), (2, 0));
 ((0, 0), (0, 1), (2, 0)); ((0, 0), (2, 0), (-2, 0));
 ((0, 0), (2, 0), (0, -1)); ((0, 0), (2, 0), (0, 0));
 ((0, 0), (2, 0), (0, 1)); ((0, 0), (2, 0), (2, 0));
 ((0, 1), (0, -1), (2, 0)); ((0, 1), (0, 0), (2, 0));
 ((0, 1), (0, 1), (2, 0)); ((0, 1), (2, 0), (0, -1));
 ((0, 1), (2, 0), (0, 0)); ((0, 1), (2, 0), (0, 1));
 ((2, 0), (-2, 0), (0, 0)); ((2, 0), (0, -1), (0, -1));
 ((2, 0), (0, -1), (0, 0)); ((2, 0), (0, -1), (0, 1));
 ((2, 0), (0, 0), (-2, 0)); ((2, 0), (0, 0), (0, -1));
 ((2, 0), (0, 0), (0, 0)); ((2, 0), (0, 0), (0, 1));
 ((2, 0), (0, 0), (2, 0)); ((2, 0), (0, 1), (0, -1));
 ((2, 0), (0, 1), (0, 0)); ((2, 0), (0, 1), (0, 1));
 ((2, 0), (2, 0), (0, 0))];;

let ortho =
  let mult (x1,y1) (x2,y2) = (x1 * x2 + 2 * y1 * y2,x1 * y2 + y1 * x2)
  and add (x1,y1) (x2,y2) = (x1 + x2,y1 + y2) in
  let dot (x1,y1,z1) (x2,y2,z2) =
    end_itlist add [mult x1 x2; mult y1 y2; mult z1 z2] in
  fun (v1,v2) -> dot v1 v2 = (0,0);;

let opairs = filter ortho (allpairs (fun a b -> a,b) points points);;

let otrips = filter (fun (a,b,c) -> ortho(a,b) && ortho(a,c))
                    (allpairs (fun a (b,c) -> a,b,c) points opairs);;

let hol_of_value =
  let tm0 = `&0` and tm1 = `&2` and tm2 = `-- &2`
  and tm3 = `sqrt(&2)` and tm4 = `--sqrt(&2)` in
  function 0,0 -> tm0 | 2,0 -> tm1 | -2,0 -> tm2 | 0,1 -> tm3 | 0,-1 -> tm4;;

let hol_of_point =
  let ptm = `vector:(real)list->real^3` in
  fun (x,y,z) -> mk_comb(ptm,mk_flist(map hol_of_value [x;y;z]));;

let SQRT_2_POW = Miz3_inline.prove
 (`sqrt(&2) pow 2 = &2`,
  ("@binding:Tutorial/Custom_tactics.ml:43:4:SQRT_2_POW:0", {miz|sqrt (&2) pow 2 = &2 by SIMP_TAC [SQRT_POW_2; REAL_POS];
|miz}));;

let PROVE_NONTRIVIAL =
  let ptm = `~(x :real^3 = vec 0)` and xtm = `x:real^3` in
  fun x -> prove(vsubst [hol_of_point x,xtm] ptm,
                 GEN_REWRITE_TAC RAND_CONV [VECTOR_ZERO] THEN
                 MP_TAC SQRT_2_POW THEN CONV_TAC REAL_RING);;

let PROVE_ORTHOGONAL =
  let ptm = `orthogonal:real^3->real^3->bool` in
  fun (x,y) ->
   prove(list_mk_comb(ptm,[hol_of_point x;hol_of_point y]),
         ONCE_REWRITE_TAC[ORTHOGONAL_VECTOR] THEN
         MP_TAC SQRT_2_POW THEN CONV_TAC REAL_RING);;

let ppoint = let p = `P:real^3->bool` in fun v -> mk_comb(p,hol_of_point v);;

let DEDUCE_POINT_TAC pts =
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC (map hol_of_point pts) THEN
  ASM_REWRITE_TAC[];;

let rec KOCHEN_SPECKER_TAC set_0 set_1 =
  if intersect set_0 set_1 <> [] then
    let p = ppoint(hd(intersect set_0 set_1)) in
    let th1 = ASSUME(mk_neg p) and th2 = ASSUME p in
    ACCEPT_TAC(EQ_MP (EQF_INTRO th1) th2)
  else
    let prf_1 = filter (fun (a,b) -> mem a set_0) opairs
    and prf_0 = filter (fun (a,b,c) -> mem a set_1 && mem b set_1) otrips in
    let new_1 = map snd prf_1 and new_0 = map (fun (a,b,c) -> c) prf_0 in
    let set_0' = union new_0 set_0 and set_1' = union new_1 set_1 in
    let del_0 = subtract set_0' set_0 and del_1 = subtract set_1' set_1 in
    if del_0 <> [] || del_1 <> [] then
       let prv_0 x =
         let a,b,_ = find (fun (a,b,c) -> c = x) prf_0 in DEDUCE_POINT_TAC [a;b]
       and prv_1 x =
         let a,_ = find (fun (a,c) -> c = x) prf_1 in DEDUCE_POINT_TAC [a] in
      let newuns = list_mk_conj
        (map ppoint del_1 @ map (mk_neg o ppoint) del_0)
      and tacs = map prv_1 del_1 @ map prv_0 del_0 in
      SUBGOAL_THEN newuns STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL tacs; ALL_TAC] THEN
      KOCHEN_SPECKER_TAC set_0' set_1'
    else
      let v = find (fun i -> not(mem i set_0) && not(mem i set_1)) points in
      ASM_CASES_TAC (ppoint v) THENL
       [KOCHEN_SPECKER_TAC set_0 (v::set_1);
        KOCHEN_SPECKER_TAC (v::set_0) set_1];;

let KOCHEN_SPECKER_LEMMA = prove
 (`!P. (!x y:real^3. ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\
                     ~(P x) ==> P y) /\
       (!x y z. ~(x = vec 0) /\ ~(y = vec 0) /\ ~(z = vec 0) /\
                orthogonal x y /\ orthogonal x z /\ orthogonal y z /\
                P x /\ P y ==> ~(P z))
       ==> F`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (ASSUME_TAC o PROVE_NONTRIVIAL) points THEN
  MAP_EVERY (ASSUME_TAC o PROVE_ORTHOGONAL) opairs THEN
  KOCHEN_SPECKER_TAC [] []);;

let NONTRIVIAL_CROSS = Miz3_inline.prove
 (`!x y. orthogonal x y /\ ~(x = vec 0) /\ ~(y = vec 0)
         ==> ~(x cross y = vec 0)`,
  ("@binding:Tutorial/Custom_tactics.ml:107:4:NONTRIVIAL_CROSS:0", {miz|forall x y.
    orthogonal x y /\ ~(x = vec 0) /\ ~(y = vec 0)
    ==> ~(x cross y = vec 0) by (REWRITE_TAC [GSYM DOT_EQ_0] THEN VEC3_TAC);
|miz}));;

let KOCHEN_SPECKER_PARADOX = Miz3_inline.prove
 (`~(?spin:real^3->num.
        !x y z. ~(x = vec 0) /\ ~(y = vec 0) /\ ~(z = vec 0) /\
                orthogonal x y /\ orthogonal x z /\ orthogonal y z
                ==> (spin x = 0) /\ (spin y = 1) /\ (spin z = 1) \/
                    (spin x = 1) /\ (spin y = 0) /\ (spin z = 1) \/
                    (spin x = 1) /\ (spin y = 1) /\ (spin z = 0))`,
  ("@binding:Tutorial/Custom_tactics.ml:112:4:KOCHEN_SPECKER_PARADOX:0", {miz|~(exists spin.
      forall x y z.
          ~(x = (vec :num->real^3) 0) /\
          ~(y = (vec :num->real^3) 0) /\
          ~(z = (vec :num->real^3) 0) /\
          orthogonal x y /\
          orthogonal x z /\
          orthogonal y z
          ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
              spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
              spin x = 1 /\ spin y = 1 /\ spin z = 0)
proof
  now [sufficient]
    let spin be real^3->num;
    assume forall x y z.
        ~(x = vec 0) /\
        ~(y = vec 0) /\
        ~(z = vec 0) /\
        orthogonal x y /\
        orthogonal x z /\
        orthogonal y z
        ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
            spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
            spin x = 1 /\ spin y = 1 /\ spin z = 0 [hyp];
    thus false
    proof
      (forall x y.
           ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
           ==> spin y = 1) /\
      (forall x y z.
           ~(x = vec 0) /\
           ~(y = vec 0) /\
           ~(z = vec 0) /\
           orthogonal x y /\
           orthogonal x z /\
           orthogonal y z /\
           spin x = 1 /\
           spin y = 1
           ==> ~(spin z = 1)) [sufficient3]
      proof
        thus forall x y.
            ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
            ==> spin y = 1
        proof
          now [sufficient8]
            let x y be real^3;
            thus (forall z.
                 ~(x = vec 0) /\
                 ~(y = vec 0) /\
                 ~(z = vec 0) /\
                 orthogonal x y /\
                 orthogonal x z /\
                 orthogonal y z
                 ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 1 /\ spin z = 0)
            ==> ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
            ==> spin y = 1
            proof
              now [sufficient9]
                assume ~(x = vec 0) [hyp10];
                assume ~(y = vec 0) [hyp11];
                assume orthogonal x y [hyp12];
                assume ~(spin x = 1) [hyp13];
                thus (forall z.
                     ~(x = vec 0) /\
                     ~(y = vec 0) /\
                     ~(z = vec 0) /\
                     orthogonal x y /\
                     orthogonal x z /\
                     orthogonal y z
                     ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                         spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                         spin x = 1 /\ spin y = 1 /\ spin z = 0)
                ==> spin y = 1 by ASM_MESON_TAC
                  [ARITH_RULE `~(1 = 0)`; NONTRIVIAL_CROSS; ORTHOGONAL_CROSS], hyp10, hyp11, hyp12, hyp13;
              end;
            qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient9;
          end;
          (forall x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z
               ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 1 /\ spin z = 0)
          ==> (forall x y.
                   ~(x = vec 0) /\
                   ~(y = vec 0) /\
                   orthogonal x y /\
                   ~(spin x = 1)
                   ==> spin y = 1) [sufficient7] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient8;
        qed by MATCH_MP_TAC, sufficient7, hyp;
        thus forall x y z.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            ~(z = vec 0) /\
            orthogonal x y /\
            orthogonal x z /\
            orthogonal y z /\
            spin x = 1 /\
            spin y = 1
            ==> ~(spin z = 1)
        proof
          now [sufficient5]
            let x y z be real^3;
            thus (~(x = vec 0) /\
             ~(y = vec 0) /\
             ~(z = vec 0) /\
             orthogonal x y /\
             orthogonal x z /\
             orthogonal y z
             ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                 spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                 spin x = 1 /\ spin y = 1 /\ spin z = 0)
            ==> ~(x = vec 0) /\
                ~(y = vec 0) /\
                ~(z = vec 0) /\
                orthogonal x y /\
                orthogonal x z /\
                orthogonal y z /\
                spin x = 1 /\
                spin y = 1
            ==> ~(spin z = 1)
            proof
              now [sufficient6]
                assume ~(x = vec 0) [hyp2];
                assume ~(y = vec 0) [hyp3];
                assume ~(z = vec 0) [hyp4];
                assume orthogonal x y [hyp5];
                assume orthogonal x z [hyp6];
                assume orthogonal y z [hyp7];
                assume spin x = 1 [hyp8];
                assume spin y = 1 [hyp9];
                thus (~(x = vec 0) /\
                 ~(y = vec 0) /\
                 ~(z = vec 0) /\
                 orthogonal x y /\
                 orthogonal x z /\
                 orthogonal y z
                 ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 1 /\ spin z = 0)
                ==> ~(spin z = 1) by ASM_MESON_TAC
                  [ARITH_RULE `~(1 = 0)`; NONTRIVIAL_CROSS; ORTHOGONAL_CROSS], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
              end;
            qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient6;
          end;
          (forall x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z
               ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 1 /\ spin z = 0)
          ==> (forall x y z.
                   ~(x = vec 0) /\
                   ~(y = vec 0) /\
                   ~(z = vec 0) /\
                   orthogonal x y /\
                   orthogonal x z /\
                   orthogonal y z /\
                   spin x = 1 /\
                   spin y = 1
                   ==> ~(spin z = 1)) [sufficient4] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient5;
        qed by MATCH_MP_TAC, sufficient4, hyp;
      end;
      ((forall x y.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            orthogonal x y /\
            ~(\x. spin x = 1) x
            ==> (\x. spin x = 1) y) /\
       (forall x y z.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            ~(z = vec 0) /\
            orthogonal x y /\
            orthogonal x z /\
            orthogonal y z /\
            (\x. spin x = 1) x /\
            (\x. spin x = 1) y
            ==> ~(\x. spin x = 1) z)
       ==> false)
      ==> false [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
    qed by MP_TAC (SPEC `\x:real^3. spin(x) = 1` KOCHEN_SPECKER_LEMMA), hyp, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

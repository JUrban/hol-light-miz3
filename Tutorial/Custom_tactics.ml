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

let KOCHEN_SPECKER_LEMMA = Miz3_inline.prove
 (`!P. (!x y:real^3. ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\
                     ~(P x) ==> P y) /\
       (!x y z. ~(x = vec 0) /\ ~(y = vec 0) /\ ~(z = vec 0) /\
                orthogonal x y /\ orthogonal x z /\ orthogonal y z /\
                P x /\ P y ==> ~(P z))
       ==> F`,
  ("@binding:Tutorial/Custom_tactics.ml:95:4:KOCHEN_SPECKER_LEMMA:0", {miz|!P.
    (!x y.
         ~(x = (vec :num->real^3) 0) /\
         ~(y = (vec :num->real^3) 0) /\
         orthogonal x y /\
         ~P x
         ==> P y) /\
    (!x y z.
         ~(x = (vec :num->real^3) 0) /\
         ~(y = (vec :num->real^3) 0) /\
         ~(z = (vec :num->real^3) 0) /\
         orthogonal x y /\
         orthogonal x z /\
         orthogonal y z /\
         P x /\
         P y
         ==> ~P z)
    ==> F [1]
proof
  !P.
      (!x y z.
           ~(x = (vec :num->real^3) 0) /\
           ~(y = (vec :num->real^3) 0) /\
           ~(z = (vec :num->real^3) 0) /\
           orthogonal x y /\
           orthogonal x z /\
           orthogonal y z /\
           P x /\
           P y
           ==> ~P z)
      ==> (!x y.
               ~(x = (vec :num->real^3) 0) /\
               ~(y = (vec :num->real^3) 0) /\
               orthogonal x y /\
               ~P x
               ==> P y)
      ==> F [2]
  proof
    let P be real^3->bool;
    assume !x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z /\
               P x /\
               P y
               ==> ~P z [3];
    assume !x y.
               ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~P x
               ==> P y [4];
    ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2)); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2));
    real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
    real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); real_neg (sqrt (real_of_num 2));
    (real_of_num 2)] =
    vec 0)
    ==> F [5]
    proof
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)] =
               vec 0) [6];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [7];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)] =
               vec 0) [8];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [9];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)] =
               vec 0) [10];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)] =
               vec 0) [11];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)] =
               vec 0) [12];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [13];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)] =
               vec 0) [14];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)] =
               vec 0) [15];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)] =
               vec 0) [16];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [17];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)] =
               vec 0) [18];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [19];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)] =
               vec 0) [20];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [21];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)] =
               vec 0) [22];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)] =
               vec 0) [23];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)] =
               vec 0) [24];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)] =
               vec 0) [25];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)] =
               vec 0) [26];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)] =
               vec 0) [27];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [28];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)] =
               vec 0) [29];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)] =
               vec 0) [30];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)] =
               vec 0) [31];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)] =
               vec 0) [32];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [33];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)] =
               vec 0) [34];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [35];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)] =
               vec 0) [36];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)] =
               vec 0) [37];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
               vec 0) [38];
      (orthogonal :real^3->real^3->bool)
      (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      (vector
      [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> F [39]
      proof
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [40];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [41];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [42];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [43];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [44];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [45];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [46];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [47];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [48];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [49];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [50];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [51];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [52];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [53];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [54];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [55];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [56];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [57];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [58];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [59];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [60];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [61];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [62];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [63];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [64];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [65];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [66];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [67];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [68];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [69];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [70];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [71];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [72];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [73];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [74];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [75];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [76];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [77];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [78];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [79];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [80];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [81];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [82];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [83];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [84];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [85];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [86];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [87];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [88];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [89];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [90];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [91];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [92];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [93];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [94];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [95];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [96];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [97];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [98];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [99];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [100];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [101];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [102];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [103];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [104];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [105];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [106];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [107];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [108];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [109];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [110];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [111];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [112];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [113];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [114];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [115];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [116];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [117];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [118];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [119];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [120];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [121];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [122];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [123];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [124];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [125];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [126];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [127];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [128];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [129];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [130];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [131];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [132];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [133];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [134];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [135];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [136];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [137];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [138];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [139];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [140];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [141];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [142];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [143];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [144];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [145];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [146];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [147];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [148];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [149];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [150];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [151];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [152];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [153];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [154];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [155];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [156];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [157];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [158];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [159];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [160];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [161];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [162];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [163];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [164];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [165];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [166];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [167];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [168];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [169];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [170];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [171];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [172];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [173];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [174];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [175];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [176];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [177];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [178];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [179];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [180];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [181];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [182];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [183];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (KOCHEN_SPECKER_TAC [] []),4,3,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,145,144,143,142,141,140,139,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,110,109,108,107,106,105,104,103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ((o) ASSUME_TAC PROVE_ORTHOGONAL) opairs),4,3,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY ((o) ASSUME_TAC PROVE_NONTRIVIAL) points),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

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

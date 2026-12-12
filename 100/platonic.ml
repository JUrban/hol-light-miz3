(* ========================================================================= *)
(* The five Platonic solids exist and there are no others.                   *)
(* ========================================================================= *)

needs "100/polyhedron.ml";;
needs "Multivariate/cross.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Some standard regular polyhedra (vertex coordinates from Wikipedia).      *)
(* ------------------------------------------------------------------------- *)

let std_tetrahedron = new_definition
 `std_tetrahedron =
     convex hull
       {vector[&1;&1;&1],vector[-- &1;-- &1;&1],
        vector[-- &1;&1;-- &1],vector[&1;-- &1;-- &1]}:real^3->bool`;;

let std_cube = new_definition
 `std_cube =
     convex hull
       {vector[&1;&1;&1],vector[&1;&1;-- &1],
        vector[&1;-- &1;&1],vector[&1;-- &1;-- &1],
        vector[-- &1;&1;&1],vector[-- &1;&1;-- &1],
        vector[-- &1;-- &1;&1],vector[-- &1;-- &1;-- &1]}:real^3->bool`;;

let std_octahedron = new_definition
 `std_octahedron =
      convex hull
       {vector[&1;&0;&0],vector[-- &1;&0;&0],
        vector[&0;&0;&1],vector[&0;&0;-- &1],
        vector[&0;&1;&0],vector[&0;-- &1;&0]}:real^3->bool`;;

let std_dodecahedron = new_definition
 `std_dodecahedron =
      let p = (&1 + sqrt(&5)) / &2 in
      convex hull
       {vector[&1;&1;&1],vector[&1;&1;-- &1],
        vector[&1;-- &1;&1],vector[&1;-- &1;-- &1],
        vector[-- &1;&1;&1],vector[-- &1;&1;-- &1],
        vector[-- &1;-- &1;&1],vector[-- &1;-- &1;-- &1],
        vector[&0;inv p;p],vector[&0;inv p;--p],
        vector[&0;--inv p;p],vector[&0;--inv p;--p],
        vector[inv p;p;&0],vector[inv p;--p;&0],
        vector[--inv p;p;&0],vector[--inv p;--p;&0],
        vector[p;&0;inv p],vector[--p;&0;inv p],
        vector[p;&0;--inv p],vector[--p;&0;--inv p]}:real^3->bool`;;

let std_icosahedron = new_definition
 `std_icosahedron =
      let p = (&1 + sqrt(&5)) / &2 in
      convex hull
       {vector[&0; &1; p],vector[&0; &1; --p],
        vector[&0; -- &1; p],vector[&0; -- &1; --p],
        vector[&1; p; &0],vector[&1; --p; &0],
        vector[-- &1; p; &0],vector[-- &1; --p; &0],
        vector[p; &0; &1],vector[--p; &0; &1],
        vector[p; &0; -- &1],vector[--p; &0; -- &1]}:real^3->bool`;;

(* ------------------------------------------------------------------------- *)
(* Slightly ad hoc conversions for computation in Q[sqrt(5)].                *)
(* Numbers are canonically represented as either a rational constant r or an *)
(* expression r1 + r2 * sqrt(5) where r2 is nonzero but r1 may be zero and   *)
(* must be present.                                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT5_OF_RAT_CONV =
  let pth = Miz3_inline.prove
   (`p = p + &0 * sqrt(&5)`,
    ("@binding:100/platonic.ml:69:12:__miz3_local_2869:0", {miz|parameter p be real;
p = p + &0 * sqrt (&5) by REAL_ARITH_TAC;
|miz})) in
  let conv = REWR_CONV pth in
  fun tm -> if is_ratconst tm then conv tm else REFL tm;;

let REAL_RAT_OF_RAT5_CONV =
  let pth = prove
   (`p + &0 * sqrt(&5) = p`,
    REAL_ARITH_TAC) in
  GEN_REWRITE_CONV TRY_CONV [pth];;

let REAL_RAT5_ADD_CONV =
  let pth = prove
    (`(a1 + b1 * sqrt(&5)) + (a2 + b2 * sqrt(&5)) =
      (a1 + a2) + (b1 + b2) * sqrt(&5)`,
     REAL_ARITH_TAC) in
  REAL_RAT_ADD_CONV ORELSEC
  (BINOP_CONV REAL_RAT5_OF_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   LAND_CONV REAL_RAT_ADD_CONV THENC
   RAND_CONV(LAND_CONV REAL_RAT_ADD_CONV) THENC
   REAL_RAT_OF_RAT5_CONV);;

let REAL_RAT5_SUB_CONV =
  let pth = prove
    (`(a1 + b1 * sqrt(&5)) - (a2 + b2 * sqrt(&5)) =
      (a1 - a2) + (b1 - b2) * sqrt(&5)`,
     REAL_ARITH_TAC) in
  REAL_RAT_SUB_CONV ORELSEC
  (BINOP_CONV REAL_RAT5_OF_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   LAND_CONV REAL_RAT_SUB_CONV THENC
   RAND_CONV(LAND_CONV REAL_RAT_SUB_CONV) THENC
   REAL_RAT_OF_RAT5_CONV);;

let REAL_RAT5_MUL_CONV =
  let pth = prove
    (`(a1 + b1 * sqrt(&5)) * (a2 + b2 * sqrt(&5)) =
      (a1 * a2 + &5 * b1 * b2) + (a1 * b2 + a2 * b1) * sqrt(&5)`,
     MP_TAC(ISPEC `&5` SQRT_POW_2) THEN CONV_TAC REAL_FIELD) in
  REAL_RAT_MUL_CONV ORELSEC
  (BINOP_CONV REAL_RAT5_OF_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   LAND_CONV(COMB_CONV (RAND_CONV REAL_RAT_MUL_CONV) THENC
             RAND_CONV REAL_RAT_MUL_CONV THENC
             REAL_RAT_ADD_CONV) THENC
   RAND_CONV(LAND_CONV
    (BINOP_CONV REAL_RAT_MUL_CONV THENC REAL_RAT_ADD_CONV)) THENC
   REAL_RAT_OF_RAT5_CONV);;

let REAL_RAT5_INV_CONV =
  let pth = Miz3_inline.prove
   (`~(a pow 2 = &5 * b pow 2)
     ==> inv(a + b * sqrt(&5)) =
         a / (a pow 2 - &5 * b pow 2) +
         --b / (a pow 2 - &5 * b pow 2) * sqrt(&5)`,
    ("@binding:100/platonic.ml:121:12:__miz3_local_4535:0", {miz|parameter a b be real;
~(a pow 2 = &5 * b pow 2)
==> inv (a + b * sqrt (&5)) =
    a / (a pow 2 - &5 * b pow 2) +
    --b / (a pow 2 - &5 * b pow 2) * sqrt (&5)
proof
  a pow 2 - &5 * b pow 2 = (a + b * sqrt (&5)) * (a - b * sqrt (&5)) [first] by (MP_TAC (SPEC `&5` SQRT_POW_2) THEN CONV_TAC REAL_FIELD);
  ~((a + b * sqrt (&5)) * (a - b * sqrt (&5)) = &0)
  ==> inv (a + b * sqrt (&5)) =
      a / ((a + b * sqrt (&5)) * (a - b * sqrt (&5))) +
      --b / ((a + b * sqrt (&5)) * (a - b * sqrt (&5))) * sqrt (&5) [second] by (REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM] THEN CONV_TAC REAL_FIELD);
  ~(a pow 2 - &5 * b pow 2 = &0)
  ==> inv (a + b * sqrt (&5)) =
      a / (a pow 2 - &5 * b pow 2) +
      --b / (a pow 2 - &5 * b pow 2) * sqrt (&5) [sufficient] by SUBGOAL_THEN
    `a pow 2 - &5 * b pow 2 = (a + b * sqrt(&5)) * (a - b * sqrt(&5))`
    SUBST1_TAC, first, second;
qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM REAL_SUB_0], sufficient;
|miz})) in
  fun tm ->
    try REAL_RAT_INV_CONV tm with Failure _ ->
    let th1 = PART_MATCH (lhs o rand) pth tm in
    let th2 = MP th1 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th1)))) in
    let th3 = CONV_RULE(funpow 2 RAND_CONV (funpow 2 LAND_CONV
                REAL_RAT_NEG_CONV)) th2 in
    let th4 = CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV
               (RAND_CONV(LAND_CONV REAL_RAT_POW_CONV THENC
                          RAND_CONV(RAND_CONV REAL_RAT_POW_CONV THENC
                                    REAL_RAT_MUL_CONV) THENC
                          REAL_RAT_SUB_CONV) THENC
                REAL_RAT_DIV_CONV)))) th3 in
    let th5 = CONV_RULE(RAND_CONV(LAND_CONV
               (RAND_CONV(LAND_CONV REAL_RAT_POW_CONV THENC
                          RAND_CONV(RAND_CONV REAL_RAT_POW_CONV THENC
                                    REAL_RAT_MUL_CONV) THENC
                          REAL_RAT_SUB_CONV) THENC
                REAL_RAT_DIV_CONV))) th4 in
    th5;;

let REAL_RAT5_DIV_CONV =
  GEN_REWRITE_CONV I [real_div] THENC
  RAND_CONV REAL_RAT5_INV_CONV THENC
  REAL_RAT5_MUL_CONV;;

let REAL_RAT5_LE_CONV =
  let lemma = prove
   (`!x y. x <= y * sqrt(&5) <=>
           x <= &0 /\ &0 <= y \/
           &0 <= x /\ &0 <= y /\ x pow 2 <= &5 * y pow 2 \/
           x <= &0 /\ y <= &0 /\ &5 * y pow 2 <= x pow 2`,
    REPEAT GEN_TAC THEN MP_TAC(ISPEC `&5` SQRT_POW_2) THEN
    REWRITE_TAC[REAL_POS] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_LE_SQUARE_ABS] THEN
    MP_TAC(ISPECL [`sqrt(&5)`; `y:real`] (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
    SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT; ARITH] THEN REAL_ARITH_TAC) in
  let pth = prove
   (`(a1 + b1 * sqrt(&5)) <= (a2 + b2 * sqrt(&5)) <=>
        a1 <= a2 /\ b1 <= b2 \/
        a2 <= a1 /\ b1 <= b2 /\ (a1 - a2) pow 2 <= &5 * (b2 - b1) pow 2 \/
        a1 <= a2 /\ b2 <= b1 /\ &5 * (b2 - b1) pow 2 <= (a1 - a2) pow 2`,
    REWRITE_TAC[REAL_ARITH
     `a + b * x <= a' + b' * x <=> a - a' <= (b' - b) * x`] THEN
    REWRITE_TAC[lemma] THEN REAL_ARITH_TAC) in
  REAL_RAT_LE_CONV ORELSEC
  (BINOP_CONV REAL_RAT5_OF_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   REAL_RAT_REDUCE_CONV);;

let REAL_RAT5_EQ_CONV =
  GEN_REWRITE_CONV I [GSYM REAL_LE_ANTISYM] THENC
  BINOP_CONV REAL_RAT5_LE_CONV THENC
  GEN_REWRITE_CONV I [AND_CLAUSES];;

(* ------------------------------------------------------------------------- *)
(* Conversions for operations on 3D vectors with coordinates in Q[sqrt(5)]   *)
(* ------------------------------------------------------------------------- *)

let VECTOR3_SUB_CONV =
  let pth = prove
   (`vector[x1;x2;x3] - vector[y1;y2;y3]:real^3 =
     vector[x1-y1; x2-y2; x3-y3]`,
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
    REWRITE_TAC[VECTOR_3; VECTOR_SUB_COMPONENT]) in
  GEN_REWRITE_CONV I [pth] THENC RAND_CONV(LIST_CONV REAL_RAT5_SUB_CONV);;

let VECTOR3_CROSS_CONV =
  let pth = prove
   (`(vector[x1;x2;x3]) cross (vector[y1;y2;y3]) =
     vector[x2 * y3 - x3 * y2; x3 * y1 - x1 * y3; x1 * y2 - x2 * y1]`,
    REWRITE_TAC[cross; VECTOR_3]) in
  GEN_REWRITE_CONV I [pth] THENC
  RAND_CONV(LIST_CONV(BINOP_CONV REAL_RAT5_MUL_CONV THENC REAL_RAT5_SUB_CONV));;

let VECTOR3_EQ_0_CONV =
  let pth = prove
   (`vector[x1;x2;x3]:real^3 = vec 0 <=>
        x1 = &0 /\ x2 = &0 /\ x3 = &0`,
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
    REWRITE_TAC[VECTOR_3; VEC_COMPONENT]) in
  GEN_REWRITE_CONV I [pth] THENC
  DEPTH_BINOP_CONV `(/\)` REAL_RAT5_EQ_CONV THENC
  REWRITE_CONV[];;

let VECTOR3_DOT_CONV =
  let pth = prove
   (`(vector[x1;x2;x3]:real^3) dot (vector[y1;y2;y3]) =
        x1*y1 + x2*y2 + x3*y3`,
    REWRITE_TAC[DOT_3; VECTOR_3]) in
  GEN_REWRITE_CONV I [pth] THENC
  DEPTH_BINOP_CONV `(+):real->real->real` REAL_RAT5_MUL_CONV THENC
  RAND_CONV REAL_RAT5_ADD_CONV THENC
  REAL_RAT5_ADD_CONV;;

(* ------------------------------------------------------------------------- *)
(* Put any irrational coordinates in our standard form.                      *)
(* ------------------------------------------------------------------------- *)

let STD_DODECAHEDRON = Miz3_inline.prove
 (`std_dodecahedron =
   convex hull
    { vector[&1; &1; &1],
      vector[&1; &1; -- &1],
      vector[&1; -- &1; &1],
      vector[&1; -- &1; -- &1],
      vector[-- &1; &1; &1],
      vector[-- &1; &1; -- &1],
      vector[-- &1; -- &1; &1],
      vector[-- &1; -- &1; -- &1],
      vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)],
      vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)],
      vector[-- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0],
      vector[-- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0],
      vector[&1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0],
      vector[&1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0],
      vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)],
      vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)]}`,
  ("@binding:100/platonic.ml:232:4:STD_DODECAHEDRON:0", {miz|std_dodecahedron =
convex hull
{vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
 vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
 vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
 vector [-- &1; -- &1; -- &1],
 vector
 [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
 vector
 [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
 vector
 [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
 vector
 [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
 vector
 [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
 vector
 [-- &1 / &2 + &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
 vector
 [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
 vector
 [&1 / &2 + -- &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
 vector
 [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
 vector
 [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
  -- &1 / &2 + &1 / &2 * sqrt (&5)],
 vector
 [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
 vector
 [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
  &1 / &2 + -- &1 / &2 * sqrt (&5)]}
proof
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
    --(&1 / &2 + &1 / &2 * sqrt (&5))],
   vector
   [&0; --(-- &1 / &2 + &1 / &2 * sqrt (&5));
    &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; --(-- &1 / &2 + &1 / &2 * sqrt (&5));
    --(&1 / &2 + &1 / &2 * sqrt (&5))],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); --(&1 / &2 + &1 / &2 * sqrt (&5));
    &0],
   vector
   [--(-- &1 / &2 + &1 / &2 * sqrt (&5)); &1 / &2 + &1 / &2 * sqrt (&5);
    &0],
   vector
   [--(-- &1 / &2 + &1 / &2 * sqrt (&5));
    --(&1 / &2 + &1 / &2 * sqrt (&5)); &0],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [--(&1 / &2 + &1 / &2 * sqrt (&5)); &0;
    -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0;
    --(-- &1 / &2 + &1 / &2 * sqrt (&5))],
   vector
   [--(&1 / &2 + &1 / &2 * sqrt (&5)); &0;
    --(-- &1 / &2 + &1 / &2 * sqrt (&5))]} =
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    &1 / &2 + -- &1 / &2 * sqrt (&5)]} [sufficient4] by (REWRITE_TAC
    [REAL_ARITH `--(a + b * sqrt(&5)) = --a + --b * sqrt(&5)`] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); (&1 + sqrt (&5)) / &2],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); --((&1 + sqrt (&5)) / &2)],
   vector
   [&0; --(-- &1 / &2 + &1 / &2 * sqrt (&5)); (&1 + sqrt (&5)) / &2],
   vector
   [&0; --(-- &1 / &2 + &1 / &2 * sqrt (&5)); --((&1 + sqrt (&5)) / &2)],
   vector [-- &1 / &2 + &1 / &2 * sqrt (&5); (&1 + sqrt (&5)) / &2; &0],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); --((&1 + sqrt (&5)) / &2); &0],
   vector
   [--(-- &1 / &2 + &1 / &2 * sqrt (&5)); (&1 + sqrt (&5)) / &2; &0],
   vector
   [--(-- &1 / &2 + &1 / &2 * sqrt (&5)); --((&1 + sqrt (&5)) / &2); &0],
   vector [(&1 + sqrt (&5)) / &2; &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [--((&1 + sqrt (&5)) / &2); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [(&1 + sqrt (&5)) / &2; &0; --(-- &1 / &2 + &1 / &2 * sqrt (&5))],
   vector
   [--((&1 + sqrt (&5)) / &2); &0; --(-- &1 / &2 + &1 / &2 * sqrt (&5))]} =
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    &1 / &2 + -- &1 / &2 * sqrt (&5)]} [sufficient3] by REWRITE_TAC [REAL_ARITH `(&1 + s) / &2 = &1 / &2 + &1 / &2 * s`], sufficient4;
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector [&0; inv ((&1 + sqrt (&5)) / &2); (&1 + sqrt (&5)) / &2],
   vector [&0; inv ((&1 + sqrt (&5)) / &2); --((&1 + sqrt (&5)) / &2)],
   vector [&0; --inv ((&1 + sqrt (&5)) / &2); (&1 + sqrt (&5)) / &2],
   vector [&0; --inv ((&1 + sqrt (&5)) / &2); --((&1 + sqrt (&5)) / &2)],
   vector [inv ((&1 + sqrt (&5)) / &2); (&1 + sqrt (&5)) / &2; &0],
   vector [inv ((&1 + sqrt (&5)) / &2); --((&1 + sqrt (&5)) / &2); &0],
   vector [--inv ((&1 + sqrt (&5)) / &2); (&1 + sqrt (&5)) / &2; &0],
   vector [--inv ((&1 + sqrt (&5)) / &2); --((&1 + sqrt (&5)) / &2); &0],
   vector [(&1 + sqrt (&5)) / &2; &0; inv ((&1 + sqrt (&5)) / &2)],
   vector [--((&1 + sqrt (&5)) / &2); &0; inv ((&1 + sqrt (&5)) / &2)],
   vector [(&1 + sqrt (&5)) / &2; &0; --inv ((&1 + sqrt (&5)) / &2)],
   vector [--((&1 + sqrt (&5)) / &2); &0; --inv ((&1 + sqrt (&5)) / &2)]} =
  (convex :(real^3->bool)->bool) hull
  {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
   vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
   vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
   vector [-- &1; -- &1; -- &1],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [-- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    -- &1 / &2 + &1 / &2 * sqrt (&5)],
   vector
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    &1 / &2 + -- &1 / &2 * sqrt (&5)]} [sufficient2] by exec_tactic "let golden_inverse =\n  prove\n    ((parse_term\n        \"inv((&1 + sqrt(&5)) / &2) = -- &1 / &2 + &1 / &2 * sqrt(&5)\"),\n      (then_ (MP_TAC (ISPEC (parse_term \"&5\") SQRT_POW_2))\n         (CONV_TAC REAL_FIELD))) in\nREWRITE_TAC [golden_inverse]", sufficient3;
  (let p = (&1 + sqrt (&5)) / &2 in
   convex hull
   {(vector :(real)list->real^3) [&1; &1; &1],
    (vector :(real)list->real^3) [&1; &1; -- &1],
    (vector :(real)list->real^3) [&1; -- &1; &1],
    (vector :(real)list->real^3) [&1; -- &1; -- &1],
    (vector :(real)list->real^3) [-- &1; &1; &1],
    (vector :(real)list->real^3) [-- &1; &1; -- &1],
    (vector :(real)list->real^3) [-- &1; -- &1; &1],
    (vector :(real)list->real^3) [-- &1; -- &1; -- &1],
    (vector :(real)list->real^3) [&0; inv p; p],
    (vector :(real)list->real^3) [&0; inv p; --p],
    (vector :(real)list->real^3) [&0; --inv p; p],
    (vector :(real)list->real^3) [&0; --inv p; --p],
    (vector :(real)list->real^3) [inv p; p; &0],
    (vector :(real)list->real^3) [inv p; --p; &0],
    (vector :(real)list->real^3) [--inv p; p; &0],
    (vector :(real)list->real^3) [--inv p; --p; &0],
    (vector :(real)list->real^3) [p; &0; inv p],
    (vector :(real)list->real^3) [--p; &0; inv p],
    (vector :(real)list->real^3) [p; &0; --inv p],
    (vector :(real)list->real^3) [--p; &0; --inv p]}) =
  convex hull
  {(vector :(real)list->real^3) [&1; &1; &1],
   (vector :(real)list->real^3) [&1; &1; -- &1],
   (vector :(real)list->real^3) [&1; -- &1; &1],
   (vector :(real)list->real^3) [&1; -- &1; -- &1],
   (vector :(real)list->real^3) [-- &1; &1; &1],
   (vector :(real)list->real^3) [-- &1; &1; -- &1],
   (vector :(real)list->real^3) [-- &1; -- &1; &1],
   (vector :(real)list->real^3) [-- &1; -- &1; -- &1],
   (vector :(real)list->real^3)
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [-- &1 / &2 + &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [&1 / &2 + -- &1 / &2 * sqrt (&5);
    -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    -- &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
    &1 / &2 + -- &1 / &2 * sqrt (&5)]} [sufficient] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient2;
qed by REWRITE_TAC [std_dodecahedron], sufficient;
|miz}));;

let STD_ICOSAHEDRON = Miz3_inline.prove
 (`std_icosahedron =
   convex hull
    { vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)],
      vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)],
      vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)],
      vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0],
      vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0],
      vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0],
      vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0],
      vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1],
      vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1],
      vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1],
      vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1]}`,
  ("@binding:100/platonic.ml:265:4:STD_ICOSAHEDRON:0", {miz|std_icosahedron =
convex hull
{vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
 vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
 vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
 vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
 vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
 vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
 vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
 vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
 vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
 vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
 vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
 vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]}
proof
  (convex :(real^3->bool)->bool) hull
  {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; &1; --(&1 / &2 + &1 / &2 * sqrt (&5))],
   vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; -- &1; --(&1 / &2 + &1 / &2 * sqrt (&5))],
   vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [&1; --(&1 / &2 + &1 / &2 * sqrt (&5)); &0],
   vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [-- &1; --(&1 / &2 + &1 / &2 * sqrt (&5)); &0],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
   vector [--(&1 / &2 + &1 / &2 * sqrt (&5)); &0; &1],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
   vector [--(&1 / &2 + &1 / &2 * sqrt (&5)); &0; -- &1]} =
  (convex :(real^3->bool)->bool) hull
  {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
   vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
   vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} [sufficient3] by (REWRITE_TAC
    [REAL_ARITH `--(a + b * sqrt(&5)) = --a + --b * sqrt(&5)`] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  (convex :(real^3->bool)->bool) hull
  {vector [&0; &1; (&1 + sqrt (&5)) / &2],
   vector [&0; &1; --((&1 + sqrt (&5)) / &2)],
   vector [&0; -- &1; (&1 + sqrt (&5)) / &2],
   vector [&0; -- &1; --((&1 + sqrt (&5)) / &2)],
   vector [&1; (&1 + sqrt (&5)) / &2; &0],
   vector [&1; --((&1 + sqrt (&5)) / &2); &0],
   vector [-- &1; (&1 + sqrt (&5)) / &2; &0],
   vector [-- &1; --((&1 + sqrt (&5)) / &2); &0],
   vector [(&1 + sqrt (&5)) / &2; &0; &1],
   vector [--((&1 + sqrt (&5)) / &2); &0; &1],
   vector [(&1 + sqrt (&5)) / &2; &0; -- &1],
   vector [--((&1 + sqrt (&5)) / &2); &0; -- &1]} =
  (convex :(real^3->bool)->bool) hull
  {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
   vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
   vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
   vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} [sufficient2] by REWRITE_TAC [REAL_ARITH `(&1 + s) / &2 = &1 / &2 + &1 / &2 * s`], sufficient3;
  (let p = (&1 + sqrt (&5)) / &2 in
   convex hull
   {(vector :(real)list->real^3) [&0; &1; p],
    (vector :(real)list->real^3) [&0; &1; --p],
    (vector :(real)list->real^3) [&0; -- &1; p],
    (vector :(real)list->real^3) [&0; -- &1; --p],
    (vector :(real)list->real^3) [&1; p; &0],
    (vector :(real)list->real^3) [&1; --p; &0],
    (vector :(real)list->real^3) [-- &1; p; &0],
    (vector :(real)list->real^3) [-- &1; --p; &0],
    (vector :(real)list->real^3) [p; &0; &1],
    (vector :(real)list->real^3) [--p; &0; &1],
    (vector :(real)list->real^3) [p; &0; -- &1],
    (vector :(real)list->real^3) [--p; &0; -- &1]}) =
  convex hull
  {(vector :(real)list->real^3) [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3)
   [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
   (vector :(real)list->real^3) [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3)
   [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
   (vector :(real)list->real^3) [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
   (vector :(real)list->real^3)
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
   (vector :(real)list->real^3)
   [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
   (vector :(real)list->real^3)
   [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} [sufficient] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient2;
qed by REWRITE_TAC [std_icosahedron], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Explicit computation of facets.                                           *)
(* ------------------------------------------------------------------------- *)

let COMPUTE_FACES_2 = Miz3_inline.prove
 (`!f s:real^3->bool.
        FINITE s
        ==> (f face_of (convex hull s) /\ aff_dim f = &2 <=>
             ?x y z. x IN s /\ y IN s /\ z IN s /\
                     let a = (z - x) cross (y - x) in
                     ~(a = vec 0) /\
                     let b = a dot x in
                     ((!w. w IN s ==> a dot w <= b) \/
                      (!w. w IN s ==> a dot w >= b)) /\
                     f = convex hull (s INTER {x | a dot x = b}))`,
  ("@binding:100/platonic.ml:290:4:COMPUTE_FACES_2:0", {miz|!f s.
    FINITE s
    ==> (f face_of convex hull s /\ aff_dim f = (int_of_num 2)) =
        (?x y z.
             x IN s /\
             y IN s /\
             z IN s /\
             (let a = vector_sub z x cross vector_sub y x in
              ~(a = vec 0) /\
              (let b = a dot x in
               ((!w. w IN s ==> real_le (a dot w) b) \/
                (!w. w IN s ==> real_ge (a dot w) b)) /\
               f = convex hull (s INTER {x | a dot x = b})))) [1]
proof
  let f s be real^3->bool;
  FINITE s
  ==> (f face_of convex hull s /\ aff_dim f = (int_of_num 2)) =
      (?x y z.
           x IN s /\
           y IN s /\
           z IN s /\
           (let a = vector_sub z x cross vector_sub y x in
            ~(a = vec 0) /\
            (let b = a dot x in
             ((!w. w IN s ==> real_le (a dot w) b) \/
              (!w. w IN s ==> real_ge (a dot w) b)) /\
             f = convex hull (s INTER {x | a dot x = b})))) [2]
  proof
    assume FINITE s [3];
    aff_dim f = (int_of_num 2)
    ==> f face_of convex hull s
    ==> (?x y z.
    x IN s /\
    y IN s /\
    z IN s /\
    (let a = vector_sub z x cross vector_sub y x in
    ~(a = vec 0) /\
    (let b = a dot x in
     ((!w. w IN s ==> real_le (a dot w) b) \/
      (!w. w IN s ==> real_ge (a dot w) b)) /\
     f = convex hull (s INTER {x | a dot x = b})))) [4]
    proof
      assume aff_dim f = (int_of_num 2) [5];
      assume f face_of convex hull s [6];
      compact s /\ f face_of convex hull s [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [FINITE_IMP_COMPACT]),3,6,5;
      ?t. t SUBSET s /\ f = convex hull t [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_CONVEX_HULL_SUBSET),3,6,5,7;
      !t.
          t SUBSET s /\ f = convex hull t
          ==> (?x y z.
                   x IN s /\
                   y IN s /\
                   z IN s /\
                   (let a = vector_sub z x cross vector_sub y x in
                    ~(a = vec 0) /\
                    (let b = a dot x in
                     ((!w. w IN s ==> real_le (a dot w) b) \/
                      (!w. w IN s ==> real_ge (a dot w) b)) /\
                     f = convex hull (s INTER {x | a dot x = b})))) [9]
      proof
        let t be real^3->bool;
        t SUBSET s
        ==> aff_dim (convex hull t) = (int_of_num 2)
        ==> convex hull t face_of convex hull s
        ==> (?x y z.
                 x IN s /\
                 y IN s /\
                 z IN s /\
                 (let a = vector_sub z x cross vector_sub y x in
                  ~(a = vec 0) /\
                  (let b = a dot x in
                   ((!w. w IN s ==> real_le (a dot w) b) \/
                    (!w. w IN s ==> real_ge (a dot w) b)) /\
                   convex hull t =
                   convex hull (s INTER {x | a dot x = b})))) [10]
        proof
          assume t SUBSET s [11];
          assume aff_dim (convex hull t) = (int_of_num 2) [12];
          assume convex hull t face_of convex hull s [13];
          t SUBSET s
          ==> aff_dim t = (int_of_num 2)
          ==> (?x y z.
                   x IN s /\
                   y IN s /\
                   z IN s /\
                   (let a = vector_sub z x cross vector_sub y x in
                    ~(a = vec 0) /\
                    (let b = a dot x in
                     ((!w. w IN s ==> real_le (a dot w) b) \/
                      (!w. w IN s ==> real_ge (a dot w) b)) /\
                     convex hull t =
                     convex hull (s INTER {x | a dot x = b})))) [14]
          proof
            assume t SUBSET s [15];
            assume aff_dim t = (int_of_num 2) [16];
            !u.
                affine hull u = affine hull t
                ==> u SUBSET t
                ==> ~affine_dependent u
                ==> (?x y z.
                         x IN s /\
                         y IN s /\
                         z IN s /\
                         (let a = vector_sub z x cross vector_sub y x in
                          ~(a = vec 0) /\
                          (let b = a dot x in
                           ((!w. w IN s ==> real_le (a dot w) b) \/
                            (!w. w IN s ==> real_ge (a dot w) b)) /\
                           convex hull t =
                           convex hull (s INTER {x | a dot x = b})))) [17]
            proof
              let u be real^3->bool;
              assume affine hull u = affine hull t [18];
              assume u SUBSET t [19];
              assume ~affine_dependent u [20];
              aff_dim u = (int_of_num 2) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFF_DIM_AFFINE_HULL]),3,13,16,15,20,19,18;
              aff_dim u = int_sub (int_of_num (CARD u)) (int_of_num 1) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFF_DIM_UNIQUE]),3,13,16,15,20,19,18;
              aff_dim u = (int_of_num 2) /\
              aff_dim u = int_sub (int_of_num (CARD u)) (int_of_num 1) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,16,15,20,19,18,21,22;
              (int_of_num (CARD u)) = (int_of_num 3) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "aff_dim(u:real^3->bool) = &2 /\\ aff_dim u = &(CARD u) - &1\n        ==> &(CARD u):int = &3"))),3,13,16,15,20,19,18,23;
              CARD u = 3 [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_EQ]),3,13,16,15,20,19,18,24;
              u HAS_SIZE 3 [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; AFFINE_INDEPENDENT_IMP_FINITE]),3,13,16,15,20,19,18,25;
              !x y z.
                  ~(y = z) /\ ~(x = y) /\ ~(x = z) /\ u = {x, y, z}
                  ==> (?x y z.
                           x IN s /\
                           y IN s /\
                           z IN s /\
                           (let a = vector_sub z x cross vector_sub y x in
                            ~(a = vec 0) /\
                            (let b = a dot x in
                             ((!w. w IN s ==> real_le (a dot w) b) \/
                              (!w. w IN s ==> real_ge (a dot w) b)) /\
                             convex hull t =
                             convex hull (s INTER {x | a dot x = b})))) [27]
              proof
                let x y z be real^3;
                ~(x = z)
                ==> ~(x = y)
                ==> ~(y = z)
                ==> u = {x, y, z}
                ==> (?x y z.
                         x IN s /\
                         y IN s /\
                         z IN s /\
                         (let a = vector_sub z x cross vector_sub y x in
                          ~(a = vec 0) /\
                          (let b = a dot x in
                           ((!w. w IN s ==> real_le (a dot w) b) \/
                            (!w. w IN s ==> real_ge (a dot w) b)) /\
                           convex hull t =
                           convex hull (s INTER {x | a dot x = b})))) [28]
                proof
                  assume ~(x = z) [29];
                  assume ~(x = y) [30];
                  assume ~(y = z) [31];
                  ~(x = z)
                  ==> ~(x = y)
                  ==> ~(y = z)
                  ==> affine hull {x, y, z} = affine hull t
                  ==> {x, y, z} SUBSET t
                  ==> ~affine_dependent {x, y, z}
                  ==> (?x y z.
                           x IN s /\
                           y IN s /\
                           z IN s /\
                           (let a = vector_sub z x cross vector_sub y x in
                            ~(a = vec 0) /\
                            (let b = a dot x in
                             ((!w. w IN s ==> real_le (a dot w) b) \/
                              (!w. w IN s ==> real_ge (a dot w) b)) /\
                             convex hull t =
                             convex hull (s INTER {x | a dot x = b})))) [32]
                  proof
                    assume ~(x = z) [33];
                    assume ~(x = y) [34];
                    assume ~(y = z) [35];
                    assume affine hull {x, y, z} = affine hull t [36];
                    assume {x, y, z} SUBSET t [37];
                    assume ~affine_dependent {x, y, z} [38];
                    !a b.
                        a dot x = b
                        ==> vector_sub z x cross vector_sub y x = a
                        ==> ~(a = vec 0) /\
                            ((!w. w IN s ==> real_le (a dot w) b) \/
                             (!w. w IN s ==> real_ge (a dot w) b)) /\
                            convex hull t =
                            convex hull (s INTER {x | a dot x = b}) [39]
                    proof
                      let a be real^3;
                      let b be real;
                      assume a dot x = b [40];
                      assume vector_sub z x cross vector_sub y x = a [41];
                      ~collinear {x, y, z} [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COLLINEAR_3_EQ_AFFINE_DEPENDENT]),3,13,16,15,38,37,36,35,34,33,41,40;
                      ~(a = vec 0)
                      ==> ~(a = vec 0) /\
                          ((!w. w IN s ==> real_le (a dot w) b) \/
                           (!w. w IN s ==> real_ge (a dot w) b)) /\
                          convex hull t =
                          convex hull (s INTER {x | a dot x = b}) [43]
                      proof
                        assume ~(a = vec 0) [44];
                        a dot x = b
                        ==> vector_sub z x cross vector_sub y x = a
                        ==> a dot y = b /\ a dot z = b [45]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),3,13,16,15,38,37,36,35,34,33,44;
                        a dot y = b /\ a dot z = b [46]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(z - x) cross (y - x) = a"; parse_term "(a:real^3) dot x = b"]),3,13,16,15,38,37,36,35,34,33,41,40,44,45;
                        a dot z = b
                        ==> a dot y = b
                        ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                             (!w. w IN s ==> real_ge (a dot w) b)) /\
                            convex hull t =
                            convex hull (s INTER {x | a dot x = b}) [47]
                        proof
                          assume a dot z = b [48];
                          assume a dot y = b [49];
                          !a' b'.
                              convex hull s SUBSET
                              {x | real_le (a' dot x) b'} /\
                              convex hull t =
                              convex hull s INTER {x | a' dot x = b'}
                              ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [50]
                          proof
                            let a' be real^3;
                            let b' be real;
                            convex hull s INTER {x | a' dot x = b'} =
                            convex hull t
                            ==> convex hull s SUBSET
                                {x | real_le (a' dot x) b'}
                            ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                 (!w. w IN s ==> real_ge (a dot w) b)) /\
                                convex hull t =
                                convex hull (s INTER {x | a dot x = b}) [51]
                            proof
                              assume convex hull s INTER
                                     {x | a' dot x = b'} =
                                     convex hull t [52];
                              assume convex hull s SUBSET
                                     {x | real_le (a' dot x) b'} [53];
                              {x, y, z} SUBSET {x | a dot x = b} [54]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52;
                              convex hull t SUBSET {x | a' dot x = b'} [55]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52;
                              t SUBSET convex hull t /\
                              convex hull t SUBSET {x | a' dot x = b'} [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,55;
                              ?t'.
                                  t SUBSET t' /\
                                  t' SUBSET {x | a' dot x = b'} [57]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull t:real^3->bool")),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,56;
                              t SUBSET {x | a' dot x = b'} [58]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,57;
                              {x, y, z} SUBSET t /\
                              t SUBSET {x | a' dot x = b'} [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,58;
                              ?t.
                                  {x, y, z} SUBSET t /\
                                  t SUBSET {x | a' dot x = b'} [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t:real^3->bool")),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,59;
                              {x, y, z} SUBSET {x | a' dot x = b'} [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,60;
                              {x, y, z} SUBSET {x | a dot x = b} /\
                              {x, y, z} SUBSET {x | a' dot x = b'} [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,54,61;
                              {x, y, z} SUBSET
                              {x | a dot x = b} INTER
                              {x | a' dot x = b'} [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_INTER]),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,62;
                              int_le (aff_dim {x, y, z})
                              (aff_dim
                              ({x | a dot x = b} INTER
                               {x | a' dot x = b'})) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,63;
                              int_le (aff_dim (affine hull {x, y, z}))
                              (aff_dim
                              ({x | a dot x = b} INTER
                               {x | a' dot x = b'})) [65]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFF_DIM_AFFINE_HULL]),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,52,64;
                              int_le (aff_dim (affine hull t))
                              (aff_dim
                              ({x | a dot x = b} INTER
                               {x | a' dot x = b'})) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SYM th])),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,65;
                              int_le (aff_dim t)
                              (aff_dim
                              ({x | a dot x = b} INTER
                               {x | a' dot x = b'})) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM AFF_DIM_AFFINE_HULL]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,66;
                              {x | a dot x = b} SUBSET
                              {v' | a' dot v' = b'}
                              ==> ~({x | a dot x = b} INTER
                                    {v' | a' dot v' = b'} =
                                    {})
                              ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [68]
                              proof
                                assume {x | a dot x = b} SUBSET
                                       {v' | a' dot v' = b'} [69];
                                assume ~({x | a dot x = b} INTER
                                         {v' | a' dot v' = b'} =
                                         {}) [70];
                                ~({x | a dot x = b} INTER (:real^3) =
                                  {})
                                ==> convex hull s INTER (:real^3) =
                                    convex hull t
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [71]
                                proof
                                  assume ~({x | a dot x = b} INTER
                                           (:real^3) =
                                           {}) [72];
                                  assume convex hull s INTER (:real^3) =
                                         convex hull t [73];
                                  ~({x | a dot x = b} = {})
                                  ==> convex hull s = convex hull t
                                  ==> ((!w.
                                            w IN s
                                            ==> real_le (a dot w) b) \/
                                       (!w.
                                            w IN s
                                            ==> real_ge (a dot w) b)) /\
                                      convex hull t =
                                      convex hull
                                      (s INTER {x | a dot x = b}) [74]
                                  proof
                                    assume ~({x | a dot x = b} = {}) [75];
                                    assume convex hull s =
                                           convex hull t [76];
                                    {x, y, z} SUBSET {x | a dot x = b} [77]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,76,75;
                                    {x, y, z} SUBSET {x | a dot x = b} /\
                                    affine {x | a dot x = b} [78]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFFINE_HYPERPLANE]),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,76,75,77;
                                    affine hull {x, y, z} SUBSET
                                    {x | a dot x = b} [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,13,16,15,38,37,35,34,33,41,40,44,49,48,53,76,75,78;
                                    affine hull t SUBSET
                                    {x | a dot x = b} [80]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,79;
                                    convex hull t SUBSET affine hull t /\
                                    affine hull t SUBSET
                                    {x | a dot x = b} [81]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HULL_SUBSET_AFFINE_HULL]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,80;
                                    ?t'.
                                        convex hull t SUBSET t' /\
                                        t' SUBSET {x | a dot x = b} [82]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "affine hull t:real^3->bool")),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,81;
                                    convex hull t SUBSET
                                    {x | a dot x = b} [83]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,82;
                                    convex hull s SUBSET
                                    {x | a dot x = b} [84]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,83;
                                    s SUBSET convex hull s /\
                                    convex hull s SUBSET
                                    {x | a dot x = b} [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,84;
                                    ?t.
                                        s SUBSET t /\
                                        t SUBSET {x | a dot x = b} [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull s:real^3->bool")),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,85;
                                    s SUBSET {x | a dot x = b} [87]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,86;
                                    s SUBSET {x | a dot x = b}
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [88]
                                    proof
                                      assume s SUBSET {x | a dot x = b} [89];
                                      (!x. x IN s ==> a dot x = b)
                                      ==> ~({x | a dot x = b} = {})
                                      ==> convex hull s = convex hull t
                                      ==> (!x.
                                               x IN convex hull s
                                               ==> real_le (a' dot x)
                                                   b')
                                      ==> a dot z = b
                                      ==> a dot y = b
                                      ==> ~(a = vec 0)
                                      ==> a dot x = b
                                      ==> vector_sub z x cross
                                          vector_sub y x =
                                          a
                                      ==> ~(x = z)
                                      ==> ~(x = y)
                                      ==> ~(y = z)
                                      ==> affine hull {x, y, z} =
                                          affine hull t
                                      ==> (!x'.
                                               x' IN {x, y, z}
                                               ==> x' IN t)
                                      ==> ~affine_dependent {x, y, z}
                                      ==> (!x. x IN t ==> x IN s)
                                      ==> (!w.
                                               w IN s
                                               ==> real_le (a dot w) b) \/
                                          (!w.
                                               w IN s
                                               ==> real_ge (a dot w) b) [90]
                                      proof
                                        assume !x.
                                                   x IN s
                                                   ==> a dot x = b [91];
                                        assume ~({x | a dot x = b} =
                                                 {}) [92];
                                        assume convex hull s =
                                               convex hull t [93];
                                        assume !x.
                                                   x IN convex hull s
                                                   ==> real_le
                                                       (a' dot x)
                                                       b' [94];
                                        assume a dot z = b [95];
                                        assume a dot y = b [96];
                                        assume ~(a = vec 0) [97];
                                        assume a dot x = b [98];
                                        assume vector_sub z x cross
                                               vector_sub y x =
                                               a [99];
                                        assume ~(x = z) [100];
                                        assume ~(x = y) [101];
                                        assume ~(y = z) [102];
                                        assume affine hull {x, y, z} =
                                               affine hull t [103];
                                        assume !x'.
                                                   x' IN {x, y, z}
                                                   ==> x' IN t [104];
                                        assume ~affine_dependent
                                                {x, y, z} [105];
                                        assume !x. x IN t ==> x IN s [106];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [real_ge; REAL_LE_REFL]),3,13,16,106,105,104,103,102,101,100,99,98,97,96,95,94,93,92,91;
                                      (!w.
                                           w IN s
                                           ==> real_le (a dot w) b) \/
                                      (!w.
                                           w IN s
                                           ==> real_ge (a dot w) b) [107]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_ELIM_THM])),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,89,90;
                                      convex hull t =
                                      convex hull
                                      (s INTER {x | a dot x = b}) [108]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SET_RULE (parse_term "s SUBSET t ==> s INTER t = s")]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,89;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,89,107,108;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s SUBSET {x:real^3 | a dot x = b}") ASSUME_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,76,75,87,88;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INTER_UNIV])),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,73,72,74;
                                {v' | a' dot v' = b'} =
                                {v' | a dot v' = b}
                                ==> ~({x | a dot x = b} INTER
                                      {v' | a dot v' = b} =
                                      {})
                                ==> convex hull s INTER
                                    {v' | a dot v' = b} =
                                    convex hull t
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [109]
                                proof
                                  assume {v' | a' dot v' = b'} =
                                         {v' | a dot v' = b} [110];
                                  assume ~({x | a dot x = b} INTER
                                           {v' | a dot v' = b} =
                                           {}) [111];
                                  assume convex hull s INTER
                                         {v' | a dot v' = b} =
                                         convex hull t [112];
                                  !v u.
                                      v IN s /\ real_lt (a dot v) b
                                      ==> u IN s /\ real_lt b (a dot u)
                                      ==> F [113]
                                  proof
                                    let v u be real^3;
                                    assume v IN s /\
                                           real_lt (a dot v) b [114];
                                    assume u IN s /\
                                           real_lt b (a dot u) [115];
                                    u IN convex hull s /\
                                    v IN convex hull s [116]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HULL_INC]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114;
                                    u IN convex hull s /\
                                    v IN convex hull s
                                    ==> real_le (a' dot u) b' /\
                                        real_le (a' dot v) b' [117]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114;
                                    real_le (a' dot u) b' /\
                                    real_le (a' dot v) b' [118]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(u:real^3) IN convex hull s /\\ v IN convex hull s") MP_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,116,117;
                                    (u IN {x | real_le (a' dot x) b'} /\
                                     ~(u IN {x | a dot x = b})) /\
                                    v IN {x | real_le (a' dot x) b'} /\
                                    ~(v IN {x | a dot x = b}) [119]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; REAL_LT_IMP_NE]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,118;
                                    (u IN {x | real_le (a' dot x) b'} /\
                                     ~(u IN {x | a' dot x = b'})) /\
                                    v IN {x | real_le (a' dot x) b'} /\
                                    ~(v IN {x | a' dot x = b'}) [120]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,119;
                                    (real_le (a' dot u) b' /\
                                     ~(a' dot u = b')) /\
                                    real_le (a' dot v) b' /\
                                    ~(a' dot v = b') [121]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "f x <= b /\\ ~(f x = b) <=>\n                    x IN {x | f x <= b} /\\ ~(x IN {x | f x = b})")]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,120;
                                    real_lt (a' dot u) b' /\
                                    real_lt (a' dot v) b' [122]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_LE]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,121;
                                    real_lt (a' dot u) b' /\
                                    real_lt (a' dot v) b'
                                    ==> F [123]
                                    proof
                                      assume real_lt (a' dot u) b' /\
                                             real_lt (a' dot v) b' [124];
                                      connected (closed_segment [u,v]) /\
                                      v IN closed_segment [u,v] /\
                                      u IN closed_segment [u,v] /\
                                      real_le (a dot v) b /\
                                      real_le b (a dot u) [125]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ENDS_IN_SEGMENT; CONNECTED_SEGMENT; REAL_LT_IMP_LE]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124;
                                      ?x y.
                                          connected
                                          (closed_segment [u,v]) /\
                                          x IN closed_segment [u,v] /\
                                          y IN closed_segment [u,v] /\
                                          real_le (a dot x) b /\
                                          real_le b (a dot y) [126]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "v:real^3"; parse_term "u:real^3"]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,125;
                                      ?w.
                                          w IN closed_segment [u,v] /\
                                          a dot w = b [127]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONNECTED_IVT_HYPERPLANE),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,126;
                                      ?w.
                                          w IN closed_segment [u,v] /\
                                          w IN {w | a dot w = b} [128]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,127;
                                      ?w.
                                          w IN closed_segment [u,v] /\
                                          w IN {w | a' dot w = b'} [129]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,128;
                                      !u'.
                                          real_le u' (real_of_num 1)
                                          ==> real_le (real_of_num 0)
                                              u'
                                          ==> real_add
                                              (real_mul
                                               (real_sub
                                                (real_of_num 1)
                                               u')
                                              (a' dot u))
                                              (real_mul u' (a' dot v)) =
                                              b'
                                          ==> F [130]
                                      proof
                                        let u' be real;
                                        assume real_le u'
                                               (real_of_num 1) [131];
                                        assume real_le (real_of_num 0)
                                               u' [132];
                                        real_lt (a' dot u) b' /\
                                        real_lt (a' dot v) b' /\
                                        real_le (real_of_num 0)
                                        (real_sub (real_of_num 1) u') /\
                                        real_le (real_of_num 0) u' /\
                                        real_add
                                        (real_sub (real_of_num 1) u')
                                        u' =
                                        (real_of_num 1) [133]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,132,131;
                                        real_lt
                                        (real_add
                                         (real_mul
                                          (real_sub (real_of_num 1) u')
                                         (a' dot u))
                                        (real_mul u' (a' dot v)))
                                        b' [134]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONVEX_BOUND_LT),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,132,131,133;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a < b ==> a = b ==> F"))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,132,131,134;
                                      ~(?u'.
                                            (real_le (real_of_num 0) u' /\
                                             real_le u' (real_of_num 1)) /\
                                            real_add
                                            (real_mul
                                             (real_sub (real_of_num 1)
                                             u')
                                            (a' dot u))
                                            (real_mul u' (a' dot v)) =
                                            b') [135]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,130;
                                      ~(?u'.
                                            real_le (real_of_num 0) u' /\
                                            real_le u' (real_of_num 1) /\
                                            (?w.
                                                 w =
                                                 vector_add
                                                 (real_sub
                                                  (real_of_num 1)
                                                  u' %
                                                  u)
                                                 (u' % v) /\
                                                 a' dot w = b')) [136]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2; DOT_RADD; DOT_RMUL; CONJ_ASSOC]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,135;
                                      ~(?u' w.
                                            (real_le (real_of_num 0) u' /\
                                             real_le u' (real_of_num 1) /\
                                             w =
                                             vector_add
                                             (real_sub (real_of_num 1)
                                              u' %
                                              u)
                                             (u' % v)) /\
                                            a' dot w = b') [137]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,136;
                                      ~(?w u'.
                                            (real_le (real_of_num 0) u' /\
                                             real_le u' (real_of_num 1) /\
                                             w =
                                             vector_add
                                             (real_sub (real_of_num 1)
                                              u' %
                                              u)
                                             (u' % v)) /\
                                            a' dot w = b') [138]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,137;
                                      (?w.
                                           w IN closed_segment [u,v] /\
                                           w IN {w | a' dot w = b'})
                                      ==> F [139]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT; IN_ELIM_THM; LEFT_AND_EXISTS_THM]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,138;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?w:real^3. w IN segment[u,v] /\\ w IN {w | a' dot w = b'}")
  MP_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,124,129,139;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a':real^3) dot u < b' /\\ a' dot v < b'")
  ASSUME_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,115,114,122,123;
                                  ~((?w. w IN s /\ real_lt b (a dot w)) /\
                                    (?w. w IN s /\ real_lt (a dot w) b)) [140]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "u:real^3"))
     (X_CHOOSE_TAC (parse_term "v:real^3")))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,113;
                                  ~(!w. w IN s ==> real_le (a dot w) b) /\
                                  ~(!w. w IN s ==> real_ge (a dot w) b)
                                  ==> F [141]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; real_ge; REAL_NOT_LE]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,140;
                                  (!w. w IN s ==> real_le (a dot w) b) \/
                                  (!w. w IN s ==> real_ge (a dot w) b) [142]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p /\\ ~q ==> F) ==> p \\/ q"))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,141;
                                  convex hull t SUBSET
                                  {x | a dot x = b} [143]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110;
                                  t SUBSET convex hull t /\
                                  convex hull t SUBSET
                                  {x | a dot x = b} [144]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,143;
                                  ?t'.
                                      t SUBSET t' /\
                                      t' SUBSET {x | a dot x = b} [145]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull t:real^3->bool")),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,144;
                                  t SUBSET {x | a dot x = b} [146]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,145;
                                  t SUBSET s /\
                                  t SUBSET {x | a dot x = b} [147]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,146;
                                  t SUBSET s INTER {x | a dot x = b} [148]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_INTER]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,147;
                                  convex hull t SUBSET
                                  convex hull
                                  (s INTER {x | a dot x = b}) [149]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MONO),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,148;
                                  convex hull {x | a dot x = b} =
                                  {v' | a dot v' = b} [150]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONVEX_HULL_EQ; CONVEX_HYPERPLANE]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110;
                                  convex hull {x | a dot x = b} SUBSET
                                  {v' | a dot v' = b} [151]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s = t ==> s SUBSET t"))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,150;
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  convex hull {x | a dot x = b} /\
                                  convex hull {x | a dot x = b} SUBSET
                                  {v' | a dot v' = b} [152]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,151;
                                  ?t.
                                      convex hull
                                      (s INTER {x | a dot x = b}) SUBSET
                                      t /\
                                      t SUBSET {v' | a dot v' = b} [153]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull {x:real^3 | a dot x = b}")),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,152;
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  {v' | a dot v' = b} [154]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,153;
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  convex hull s /\
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  {v' | a dot v' = b} [155]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,154;
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  convex hull s INTER
                                  {v' | a dot v' = b} [156]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_INTER]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,111,110,155;
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  convex hull t [157]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,156;
                                  convex hull t SUBSET
                                  convex hull
                                  (s INTER {x | a dot x = b}) /\
                                  convex hull
                                  (s INTER {x | a dot x = b}) SUBSET
                                  convex hull t [158]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,149,157;
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [159]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,158;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,112,111,110,142,159;
                                {v' | a' dot v' = b'} =
                                {v' | a dot v' = b}
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [160]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,70,109;
                                {v' | a' dot v' = b'} = (:real^3) \/
                                {v' | a dot v' = b} =
                                {v' | a' dot v' = b'}
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [161]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC ((o) MP_TAC SYM))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,70,71,160;
                                {v' | a dot v' = b} = {} \/
                                {v' | a' dot v' = b'} = (:real^3) \/
                                {v' | a dot v' = b} =
                                {v' | a' dot v' = b'}
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [162]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HYPERPLANE_EQ_EMPTY]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,70,161;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET_HYPERPLANES]))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,70,69,162;
                              int_le (int_of_num 2)
                              (if {x | a dot x = b} INTER
                                  {v' | a' dot v' = b'} =
                                  {}
                               then int_neg (int_of_num 1)
                               else if {x | a dot x = b} SUBSET
                                       {v' | a' dot v' = b'}
                                    then int_sub (int_of_num 3)
                                         (int_of_num 1)
                                    else int_sub
                                         (int_sub (int_of_num 3)
                                         (int_of_num 1))
                                         (int_of_num 1))
                              ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [163]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (CONV_TAC INT_REDUCE_CONV))),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,68;
                              int_le (aff_dim t)
                              (aff_dim
                              ({x | a dot x = b} INTER
                               {x | a' dot x = b'}))
                              ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [164] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [AFF_DIM_AFFINE_INTER_HYPERPLANE;
  AFF_DIM_HYPERPLANE;
  AFFINE_HYPERPLANE;
  DIMINDEX_3]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,163;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "aff_dim(t:real^3->bool)\n      <= aff_dim({x:real^3 | a dot x = b} INTER {x | a' dot x = b'})")
  MP_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,53,52,67,164;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,51;
                          (?a b.
                               convex hull s SUBSET
                               {x | real_le (a dot x) b} /\
                               convex hull t =
                               convex hull s INTER {x | a dot x = b})
                          ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                               (!w. w IN s ==> real_ge (a dot w) b)) /\
                              convex hull t =
                              convex hull (s INTER {x | a dot x = b}) [165]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,50;
                          (polyhedron (convex hull s)
                           ==> (convex hull t exposed_face_of
                                convex hull s) =
                               (convex hull t face_of convex hull s))
                          ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                               (!w. w IN s ==> real_ge (a dot w) b)) /\
                              convex hull t =
                              convex hull (s INTER {x | a dot x = b}) [166]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [POLYHEDRON_CONVEX_HULL; exposed_face_of]),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,165;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "convex hull s:real^3->bool";
     parse_term "convex hull t:real^3->bool"] EXPOSED_FACE_OF_POLYHEDRON)),3,13,16,15,38,37,36,35,34,33,41,40,44,49,48,166;
                        ((!w. w IN s ==> real_le (a dot w) b) \/
                         (!w. w IN s ==> real_ge (a dot w) b)) /\
                        convex hull t =
                        convex hull (s INTER {x | a dot x = b}) [167] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:real^3) dot y = b /\\ (a:real^3) dot z = b")
  STRIP_ASSUME_TAC),3,13,16,15,38,37,36,35,34,33,41,40,44,46,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,16,15,38,37,36,35,34,33,41,40,44,167;
                      ~collinear
                       {vec 0, vector_sub z x, vector_sub y x}
                      ==> ~(a = vec 0) /\
                          ((!w. w IN s ==> real_le (a dot w) b) \/
                           (!w. w IN s ==> real_ge (a dot w) b)) /\
                          convex hull t =
                          convex hull (s INTER {x | a dot x = b}) [168]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CROSS_EQ_0]),3,13,16,15,38,37,36,35,34,33,41,40,43;
                      ~collinear {z, x, y}
                      ==> ~(a = vec 0) /\
                          ((!w. w IN s ==> real_le (a dot w) b) \/
                           (!w. w IN s ==> real_ge (a dot w) b)) /\
                          convex hull t =
                          convex hull (s INTER {x | a dot x = b}) [169]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COLLINEAR_3]),3,13,16,15,38,37,36,35,34,33,41,40,168;
                      ~collinear {x, y, z}
                      ==> ~(a = vec 0) /\
                          ((!w. w IN s ==> real_le (a dot w) b) \/
                           (!w. w IN s ==> real_ge (a dot w) b)) /\
                          convex hull t =
                          convex hull (s INTER {x | a dot x = b}) [170]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "{x,y,z} = {z,x,y}")]),3,13,16,15,38,37,36,35,34,33,41,40,169;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~collinear{x:real^3,y,z}") MP_TAC),3,13,16,15,38,37,36,35,34,33,41,40,42,170;
                    let a = vector_sub z x cross vector_sub y x in
                    ~(a = vec 0) /\
                    (let b = a dot x in
                     ((!w. w IN s ==> real_le (a dot w) b) \/
                      (!w. w IN s ==> real_ge (a dot w) b)) /\
                     convex hull t =
                     convex hull (s INTER {x | a dot x = b})) [171]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),3,13,16,15,38,37,36,35,34,33,39;
                    x IN s /\
                    y IN s /\
                    z IN s /\
                    (let a = vector_sub z x cross vector_sub y x in
                     ~(a = vec 0) /\
                     (let b = a dot x in
                      ((!w. w IN s ==> real_le (a dot w) b) \/
                       (!w. w IN s ==> real_ge (a dot w) b)) /\
                      convex hull t =
                      convex hull (s INTER {x | a dot x = b}))) [172]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 3 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])),3,13,16,15,38,37,36,35,34,33,171;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "x:real^3"; parse_term "y:real^3"; parse_term "z:real^3"]),3,13,16,15,38,37,36,35,34,33,172;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),3,13,16,15,20,19,18,31,30,29,32;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3,13,16,15,20,19,18,28;
              !a a' a''.
                  ~(a' = a'') /\
                  ~(a = a') /\
                  ~(a = a'') /\
                  u = {a, a', a''}
                  ==> (?x y z.
                           x IN s /\
                           y IN s /\
                           z IN s /\
                           (let a = vector_sub z x cross vector_sub y x in
                            ~(a = vec 0) /\
                            (let b = a dot x in
                             ((!w. w IN s ==> real_le (a dot w) b) \/
                              (!w. w IN s ==> real_ge (a dot w) b)) /\
                             convex hull t =
                             convex hull (s INTER {x | a dot x = b})))) [173]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:real^3"; parse_term "y:real^3"; parse_term "z:real^3"]),3,13,16,15,20,19,18,27;
              (?a a' a''.
                   ~(a' = a'') /\
                   ~(a = a') /\
                   ~(a = a'') /\
                   u = {a, a', a''})
              ==> (?x y z.
                       x IN s /\
                       y IN s /\
                       z IN s /\
                       (let a = vector_sub z x cross vector_sub y x in
                        ~(a = vec 0) /\
                        (let b = a dot x in
                         ((!w. w IN s ==> real_le (a dot w) b) \/
                          (!w. w IN s ==> real_ge (a dot w) b)) /\
                         convex hull t =
                         convex hull (s INTER {x | a dot x = b})))) [174]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),3,13,16,15,20,19,18,173;
              u HAS_SIZE 3
              ==> (?x y z.
                       x IN s /\
                       y IN s /\
                       z IN s /\
                       (let a = vector_sub z x cross vector_sub y x in
                        ~(a = vec 0) /\
                        (let b = a dot x in
                         ((!w. w IN s ==> real_le (a dot w) b) \/
                          (!w. w IN s ==> real_ge (a dot w) b)) /\
                         convex hull t =
                         convex hull (s INTER {x | a dot x = b})))) [175]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),3,13,16,15,20,19,18,174;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(u:real^3->bool) HAS_SIZE 3") MP_TAC),3,13,16,15,20,19,18,26,175;
            (?b.
                 ~affine_dependent b /\
                 b SUBSET t /\
                 affine hull b = affine hull t)
            ==> (?x y z.
                     x IN s /\
                     y IN s /\
                     z IN s /\
                     (let a = vector_sub z x cross vector_sub y x in
                      ~(a = vec 0) /\
                      (let b = a dot x in
                       ((!w. w IN s ==> real_le (a dot w) b) \/
                        (!w. w IN s ==> real_ge (a dot w) b)) /\
                       convex hull t =
                       convex hull (s INTER {x | a dot x = b})))) [176]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real^3->bool") STRIP_ASSUME_TAC)),3,13,16,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "t:real^3->bool") AFFINE_BASIS_EXISTS)),3,13,16,15,176;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFF_DIM_CONVEX_HULL])),3,13,12,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),3,6,5,10;
      (?t. t SUBSET s /\ f = convex hull t)
      ==> (?x y z.
               x IN s /\
               y IN s /\
               z IN s /\
               (let a = vector_sub z x cross vector_sub y x in
                ~(a = vec 0) /\
                (let b = a dot x in
                 ((!w. w IN s ==> real_le (a dot w) b) \/
                  (!w. w IN s ==> real_ge (a dot w) b)) /\
                 f = convex hull (s INTER {x | a dot x = b})))) [177]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real^3->bool") MP_TAC)),3,6,5,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?t:real^3->bool. t SUBSET s /\\ f = convex hull t")
  MP_TAC),3,6,5,8,177;
    f face_of convex hull s /\ aff_dim f = (int_of_num 2)
    ==> (?x y z.
    x IN s /\
    y IN s /\
    z IN s /\
    (let a = vector_sub z x cross vector_sub y x in
    ~(a = vec 0) /\
    (let b = a dot x in
     ((!w. w IN s ==> real_le (a dot w) b) \/
      (!w. w IN s ==> real_ge (a dot w) b)) /\
     f = convex hull (s INTER {x | a dot x = b})))) [178]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
    !z y x.
    x IN s /\
    y IN s /\
    z IN s /\
    (let a = vector_sub z x cross vector_sub y x in
    ~(a = vec 0) /\
    (let b = a dot x in
    ((!w. w IN s ==> real_le (a dot w) b) \/
    (!w. w IN s ==> real_ge (a dot w) b)) /\
    f = convex hull (s INTER {x | a dot x = b})))
    ==> f face_of convex hull s /\ aff_dim f = (int_of_num 2) [179]
    proof
      let z y x be real^3;
      !a b.
          a dot x = b
          ==> vector_sub z x cross vector_sub y x = a
          ==> x IN s /\
              y IN s /\
              z IN s /\
              ~(a = vec 0) /\
              ((!w. w IN s ==> real_le (a dot w) b) \/
               (!w. w IN s ==> real_ge (a dot w) b)) /\
              f = convex hull (s INTER {x | a dot x = b})
          ==> f face_of convex hull s /\ aff_dim f = (int_of_num 2) [180]
      proof
        let a be real^3;
        let b be real;
        assume a dot x = b [181];
        assume vector_sub z x cross vector_sub y x = a [182];
        f = convex hull (s INTER {x | a dot x = b})
        ==> (!w. w IN s ==> real_le (a dot w) b) \/
            (!w. w IN s ==> real_ge (a dot w) b)
        ==> ~(a = vec 0)
        ==> z IN s
        ==> y IN s
        ==> x IN s
        ==> f face_of convex hull s /\ aff_dim f = (int_of_num 2) [183]
        proof
          assume f = convex hull (s INTER {x | a dot x = b}) [184];
          assume (!w. w IN s ==> real_le (a dot w) b) \/
                 (!w. w IN s ==> real_ge (a dot w) b) [185];
          assume ~(a = vec 0) [186];
          assume z IN s [187];
          assume y IN s [188];
          assume x IN s [189];
          convex hull {x | a dot x = b} = {x | a dot x = b} [190]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONVEX_HULL_EQ; CONVEX_HYPERPLANE]),3,182,181,189,188,187,186,185,184;
          convex hull {x | a dot x = b} SUBSET {x | a dot x = b} [191]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s = t ==> s SUBSET t"))),3,182,181,189,188,187,186,185,184,190;
          convex hull (s INTER {x | a dot x = b}) SUBSET
          convex hull {x | a dot x = b} /\
          convex hull {x | a dot x = b} SUBSET {x | a dot x = b} [192]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),3,182,181,189,188,187,186,185,184,191;
          ?t.
              convex hull (s INTER {x | a dot x = b}) SUBSET t /\
              t SUBSET {x | a dot x = b} [193]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull {x:real^3 | a dot x = b}")),3,182,181,189,188,187,186,185,184,192;
          convex hull (s INTER {x | a dot x = b}) SUBSET
          {x | a dot x = b} [194]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,182,181,189,188,187,186,185,184,193;
          convex hull (s INTER {x | a dot x = b}) SUBSET
          convex hull s INTER {x | a dot x = b} [195]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTER; HULL_MONO; INTER_SUBSET]),3,182,181,189,188,187,186,185,184,194;
          s SUBSET {x | a dot x = b}
          ==> convex hull s INTER {x | a dot x = b} SUBSET
              convex hull (s INTER {x | a dot x = b}) [196]
          proof
            assume s SUBSET {x | a dot x = b} [197];
            convex hull s INTER {x | a dot x = b} SUBSET convex hull s [198]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,182,181,189,188,187,186,185,184,197;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "s SUBSET t ==> s INTER t = s")]),3,182,181,189,188,187,186,185,184,197,198;
          ~(s SUBSET {x | a dot x = b})
          ==> convex hull s INTER {x | a dot x = b} SUBSET
              convex hull (s INTER {x | a dot x = b}) [199]
          proof
            assume ~(s SUBSET {x | a dot x = b}) [200];
            s INTER {x | a dot x = b} SUBSET
            convex hull (s INTER {x | a dot x = b}) /\
            s DIFF {x | a dot x = b} SUBSET
            convex hull (s DIFF {x | a dot x = b}) [201]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [HULL_SUBSET]),3,182,181,189,188,187,186,185,184,200;
            s SUBSET
            convex hull (s INTER {x | a dot x = b}) UNION
            convex hull (s DIFF {x | a dot x = b}) [202]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s INTER t SUBSET (P hull (s INTER t)) /\\\n          s DIFF t SUBSET (P hull (s DIFF t))\n          ==> s SUBSET (P hull (s INTER t)) UNION (P hull (s DIFF t))"))),3,182,181,189,188,187,186,185,184,200,201;
            convex hull s SUBSET
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) [203]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MONO),3,182,181,189,188,187,186,185,184,200,202;
            convex hull s INTER {x | a dot x = b} SUBSET
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) INTER
            {x | a dot x = b} [204]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> (s INTER u) SUBSET (t INTER u)"))),3,182,181,189,188,187,186,185,184,200,203;
            ~(s INTER {x | a dot x = b} = {}) /\
            ~(s DIFF {x | a dot x = b} = {}) [205]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,182,181,189,188,187,186,185,184,200;
            convex (convex hull (s INTER {x | a dot x = b})) /\
            ~(convex hull (s INTER {x | a dot x = b}) = {}) /\
            convex (convex hull (s DIFF {x | a dot x = b})) /\
            ~(convex hull (s DIFF {x | a dot x = b}) = {}) [206]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CONVEX_CONVEX_HULL; CONVEX_HULL_EQ_EMPTY]),3,182,181,189,188,187,186,185,184,200,205;
            !p q u.
                p IN convex hull (s INTER {x | a dot x = b})
                ==> q IN convex hull (s DIFF {x | a dot x = b})
                ==> real_le (real_of_num 0) u
                ==> real_le u (real_of_num 1)
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    {x | a dot x = b}
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    convex hull (s INTER {x | a dot x = b}) [207]
            proof
              let p q be real^3;
              let u be real;
              real_le u (real_of_num 1)
              ==> real_le (real_of_num 0) u
              ==> q IN convex hull (s DIFF {x | a dot x = b})
              ==> p IN convex hull (s INTER {x | a dot x = b})
              ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                  {x | a dot x = b}
              ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                  convex hull (s INTER {x | a dot x = b}) [208]
              proof
                assume real_le u (real_of_num 1) [209];
                assume real_le (real_of_num 0) u [210];
                assume q IN convex hull (s DIFF {x | a dot x = b}) [211];
                assume p IN convex hull (s INTER {x | a dot x = b}) [212];
                u = (real_of_num 0)
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    {x | a dot x = b}
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    convex hull (s INTER {x | a dot x = b}) [213]
                proof
                  assume u = (real_of_num 0) [214];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "(&1 - &0) % p + &0 % q:real^N = p")]),3,182,181,189,188,187,186,185,184,200,212,211,210,209,214;
                ~(u = (real_of_num 0))
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    {x | a dot x = b}
                ==> vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    convex hull (s INTER {x | a dot x = b}) [215]
                proof
                  assume ~(u = (real_of_num 0)) [216];
                  (!w. w IN s ==> real_le (a dot w) b)
                  ==> ~(real_add
                        (real_mul (real_sub (real_of_num 1) u)
                        (a dot p))
                        (real_mul u (a dot q)) =
                        b) [217]
                  proof
                    assume !w. w IN s ==> real_le (a dot w) b [218];
                    s INTER {x | a dot x = b} SUBSET {x | a dot x = b} [219]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,182,181,189,188,187,186,184,200,211,210,209,216,218;
                    s INTER {x | a dot x = b} SUBSET {x | a dot x = b} /\
                    convex {x | a dot x = b} [220]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HYPERPLANE]),3,182,181,189,188,187,186,184,200,211,210,209,216,218,219;
                    convex hull (s INTER {x | a dot x = b}) SUBSET
                    {x | a dot x = b} [221]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,200,211,210,209,216,218,220;
                    p IN {x | a dot x = b} [222]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,221;
                    p IN {x | a dot x = b}
                    ==> real_mul (real_sub (real_of_num 1) u) (a dot p) =
                        real_mul (real_sub (real_of_num 1) u) b [223]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM]),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218;
                    real_mul (real_sub (real_of_num 1) u) (a dot p) =
                    real_mul (real_sub (real_of_num 1) u) b [224]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p IN {x:real^3 | a dot x = b}") MP_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,222,223;
                    real_lt (real_of_num 0) u [225]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218;
                    s DIFF {x | a dot x = b} SUBSET
                    {x | real_lt (a dot x) b} [226]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_DIFF; IN_ELIM_THM; REAL_LT_LE]),3,182,181,189,188,187,186,184,200,212,210,209,216,218;
                    s DIFF {x | a dot x = b} SUBSET
                    {x | real_lt (a dot x) b} /\
                    convex {x | real_lt (a dot x) b} [227]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_LT]),3,182,181,189,188,187,186,184,200,212,210,209,216,218,226;
                    convex hull (s DIFF {x | a dot x = b}) SUBSET
                    {x | real_lt (a dot x) b} [228]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,200,212,210,209,216,218,227;
                    q IN {x | real_lt (a dot x) b} [229]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,228;
                    real_lt (a dot q) b [230]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "(a:real^3) dot q < b <=> q IN {x | a dot x < b}")]),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,229;
                    real_lt (real_of_num 0) u /\ real_lt (a dot q) b [231]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,225,230;
                    real_lt (real_mul u (a dot q)) (real_mul u b) [232]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,231;
                    real_mul (real_sub (real_of_num 1) u) (a dot p) =
                    real_mul (real_sub (real_of_num 1) u) b /\
                    real_lt (real_mul u (a dot q)) (real_mul u b) [233]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,224,232;
                    real_lt
                    (real_add
                     (real_mul (real_sub (real_of_num 1) u) (a dot p))
                    (real_mul u (a dot q)))
                    b [234]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&1 - u) * p = (&1 - u) * b /\\ u * q < u * b\n          ==> (&1 - u) * p + u * q < b"))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,233;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x < y ==> ~(x = y)"))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,218,234;
                  (!w. w IN s ==> real_ge (a dot w) b)
                  ==> ~(real_add
                        (real_mul (real_sub (real_of_num 1) u)
                        (a dot p))
                        (real_mul u (a dot q)) =
                        b) [235]
                  proof
                    assume !w. w IN s ==> real_ge (a dot w) b [236];
                    s INTER {x | a dot x = b} SUBSET {x | a dot x = b} [237]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,182,181,189,188,187,186,184,200,211,210,209,216,236;
                    s INTER {x | a dot x = b} SUBSET {x | a dot x = b} /\
                    convex {x | a dot x = b} [238]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HYPERPLANE]),3,182,181,189,188,187,186,184,200,211,210,209,216,236,237;
                    convex hull (s INTER {x | a dot x = b}) SUBSET
                    {x | a dot x = b} [239]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,200,211,210,209,216,236,238;
                    p IN {x | a dot x = b} [240]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,239;
                    p IN {x | a dot x = b}
                    ==> real_mul (real_sub (real_of_num 1) u) (a dot p) =
                        real_mul (real_sub (real_of_num 1) u) b [241]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM]),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236;
                    real_mul (real_sub (real_of_num 1) u) (a dot p) =
                    real_mul (real_sub (real_of_num 1) u) b [242]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p IN {x:real^3 | a dot x = b}") MP_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,240,241;
                    real_lt (real_of_num 0) u [243]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236;
                    (!w. w IN s ==> real_le b (a dot w))
                    ==> s DIFF {x | a dot x = b} SUBSET
                        {x | real_gt (a dot x) b} [244]
                    proof
                      assume !w. w IN s ==> real_le b (a dot w) [245];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_DIFF; IN_ELIM_THM; real_gt; REAL_LT_LE]),3,182,181,189,188,187,186,184,200,212,210,209,216,245;
                    s DIFF {x | a dot x = b} SUBSET
                    {x | real_gt (a dot x) b} [246]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [real_ge])),3,182,181,189,188,187,186,184,200,212,210,209,216,236,244;
                    s DIFF {x | a dot x = b} SUBSET
                    {x | real_gt (a dot x) b} /\
                    convex {x | real_gt (a dot x) b} [247]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_GT]),3,182,181,189,188,187,186,184,200,212,210,209,216,236,246;
                    convex hull (s DIFF {x | a dot x = b}) SUBSET
                    {x | real_gt (a dot x) b} [248]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,200,212,210,209,216,236,247;
                    q IN {x | real_gt (a dot x) b} [249]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,248;
                    real_gt (a dot q) b [250]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "(a:real^3) dot q > b <=> q IN {x | a dot x > b}")]),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,249;
                    real_lt b (a dot q) [251]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_gt]),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,250;
                    real_lt (real_of_num 0) u /\ real_lt b (a dot q) [252]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,243,251;
                    real_lt (real_mul u b) (real_mul u (a dot q)) [253]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,252;
                    real_mul (real_sub (real_of_num 1) u) (a dot p) =
                    real_mul (real_sub (real_of_num 1) u) b /\
                    real_lt (real_mul u b) (real_mul u (a dot q)) [254]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,242,253;
                    real_gt
                    (real_add
                     (real_mul (real_sub (real_of_num 1) u) (a dot p))
                    (real_mul u (a dot q)))
                    b [255]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&1 - u) * p = (&1 - u) * b /\\ u * b < u * q\n          ==> (&1 - u) * p + u * q > b"))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,254;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x > y ==> ~(x = y)"))),3,182,181,189,188,187,186,184,200,212,211,210,209,216,236,255;
                  ~(real_add
                    (real_mul (real_sub (real_of_num 1) u) (a dot p))
                    (real_mul u (a dot q)) =
                    b) [256]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),3,182,181,189,188,187,186,185,184,200,212,211,210,209,216,217,235;
                  ~(a dot
                    vector_add (real_sub (real_of_num 1) u % p) (u % q) =
                    b) [257]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DOT_RADD; DOT_RMUL]),3,182,181,189,188,187,186,185,184,200,212,211,210,209,216,256;
                  ~(vector_add (real_sub (real_of_num 1) u % p) (u % q) IN
                    {x | a dot x = b}) [258]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,182,181,189,188,187,186,185,184,200,212,211,210,209,216,257;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),3,182,181,189,188,187,186,185,184,200,212,211,210,209,216,258;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = &0")),3,182,181,189,188,187,186,185,184,200,212,211,210,209,213,215;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 DISCH_TAC),3,182,181,189,188,187,186,185,184,200,208;
            !x u y.
                x IN convex hull (s INTER {x | a dot x = b})
                ==> y IN convex hull (s DIFF {x | a dot x = b})
                ==> real_le (real_of_num 0) u
                ==> real_le u (real_of_num 1)
                ==> vector_add (real_sub (real_of_num 1) u % x) (u % y) IN
                    {x | a dot x = b}
                ==> vector_add (real_sub (real_of_num 1) u % x) (u % y) IN
                    convex hull (s INTER {x | a dot x = b}) [259]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:real^3"; parse_term "u:real"; parse_term "q:real^3"]),3,182,181,189,188,187,186,185,184,200,207;
            {vector_add (real_sub (real_of_num 1) u % x) (u % y) | 
            x IN convex hull (s INTER {x | a dot x = b}) /\
            y IN convex hull (s DIFF {x | a dot x = b}) /\
            real_le (real_of_num 0) u /\
            real_le u (real_of_num 1)} INTER
            {x | a dot x = b} SUBSET
            convex hull (s INTER {x | a dot x = b}) [260]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INTER; IMP_CONJ; FORALL_IN_GSPEC]),3,182,181,189,188,187,186,185,184,200,259;
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) =
            {vector_add (real_sub (real_of_num 1) u % x) (u % y) | 
            x IN convex hull (s INTER {x | a dot x = b}) /\
            y IN convex hull (s DIFF {x | a dot x = b}) /\
            real_le (real_of_num 0) u /\
            real_le u (real_of_num 1)}
            ==> convex hull
                (convex hull (s INTER {x | a dot x = b}) UNION
                 convex hull (s DIFF {x | a dot x = b})) INTER
                {x | a dot x = b} SUBSET
                convex hull (s INTER {x | a dot x = b}) [261]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,182,181,189,188,187,186,185,184,200,260;
            (convex (convex hull (s INTER {x | a dot x = b})) /\
             ~(convex hull (s INTER {x | a dot x = b}) = {}) /\
             convex (convex hull (s DIFF {x | a dot x = b})) /\
             ~(convex hull (s DIFF {x | a dot x = b}) = {})
             ==> convex hull
                 (convex hull (s INTER {x | a dot x = b}) UNION
                  convex hull (s DIFF {x | a dot x = b})) =
                 {vector_add (real_sub (real_of_num 1) u % x) (u % y) | 
                 x IN convex hull (s INTER {x | a dot x = b}) /\
                 y IN convex hull (s DIFF {x | a dot x = b}) /\
                 real_le (real_of_num 0) u /\
                 real_le u (real_of_num 1)})
            ==> convex hull
                (convex hull (s INTER {x | a dot x = b}) UNION
                 convex hull (s DIFF {x | a dot x = b})) INTER
                {x | a dot x = b} SUBSET
                convex hull (s INTER {x | a dot x = b}) [262]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,182,181,189,188,187,186,185,184,200,206,261;
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) INTER
            {x | a dot x = b} SUBSET
            convex hull (s INTER {x | a dot x = b}) [263] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o)
        ((o)
           ((o) MP_TAC
              (PART_MATCH ((o) lhs rand) CONVEX_HULL_UNION_NONEMPTY_EXPLICIT))
           lhand) lhand) snd)),3,182,181,189,188,187,186,185,184,200,262;
            convex hull s INTER {x | a dot x = b} SUBSET
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) INTER
            {x | a dot x = b} /\
            convex hull
            (convex hull (s INTER {x | a dot x = b}) UNION
             convex hull (s DIFF {x | a dot x = b})) INTER
            {x | a dot x = b} SUBSET
            convex hull (s INTER {x | a dot x = b}) [264]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,200,204,263;
            ?t.
                convex hull s INTER {x | a dot x = b} SUBSET t /\
                t SUBSET convex hull (s INTER {x | a dot x = b}) [265]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "convex hull (convex hull (s INTER {x:real^3 | a dot x = b}) UNION\n                     convex hull (s DIFF {x | a dot x = b})) INTER\n        {x | a dot x = b}")),3,182,181,189,188,187,186,185,184,200,264;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),3,182,181,189,188,187,186,185,184,200,265;
          convex hull s INTER {x | a dot x = b} SUBSET
          convex hull (s INTER {x | a dot x = b}) [266]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s SUBSET {x:real^3 | a dot x = b}")),3,182,181,189,188,187,186,185,184,196,199;
          convex hull (s INTER {x | a dot x = b}) SUBSET
          convex hull s INTER {x | a dot x = b} /\
          convex hull s INTER {x | a dot x = b} SUBSET
          convex hull (s INTER {x | a dot x = b}) [267]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,195,266;
          convex hull (s INTER {x | a dot x = b}) =
          convex hull s INTER {x | a dot x = b} [268]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),3,182,181,189,188,187,186,185,184,267;
          (!w. w IN s ==> real_le (a dot w) b)
          ==> convex hull s INTER {x | a dot x = b} face_of
              convex hull s [269]
          proof
            assume !w. w IN s ==> real_le (a dot w) b [270];
            s SUBSET {x | real_le (a dot x) b} [271]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),3,182,181,189,188,187,186,184,270;
            s SUBSET {x | real_le (a dot x) b} /\
            convex {x | real_le (a dot x) b} [272]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_LE]),3,182,181,189,188,187,186,184,270,271;
            convex hull s SUBSET {x | real_le (a dot x) b} [273]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,270,272;
            !x. x IN convex hull s ==> real_le (a dot x) b [274]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [SET_RULE (parse_term "(!x. x IN s ==> P x) <=> s SUBSET {x | P x}")]),3,182,181,189,188,187,186,184,270,273;
            convex (convex hull s) /\
            (!x. x IN convex hull s ==> real_le (a dot x) b) [275]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),3,182,181,189,188,187,186,184,270,274;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_INTER_SUPPORTING_HYPERPLANE_LE),3,182,181,189,188,187,186,184,270,275;
          (!w. w IN s ==> real_ge (a dot w) b)
          ==> convex hull s INTER {x | a dot x = b} face_of
              convex hull s [276]
          proof
            assume !w. w IN s ==> real_ge (a dot w) b [277];
            s SUBSET {x | real_ge (a dot x) b} [278]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),3,182,181,189,188,187,186,184,277;
            s SUBSET {x | real_ge (a dot x) b} /\
            convex {x | real_ge (a dot x) b} [279]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_GE]),3,182,181,189,188,187,186,184,277,278;
            convex hull s SUBSET {x | real_ge (a dot x) b} [280]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,184,277,279;
            !x. x IN convex hull s ==> real_ge (a dot x) b [281]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [SET_RULE (parse_term "(!x. x IN s ==> P x) <=> s SUBSET {x | P x}")]),3,182,181,189,188,187,186,184,277,280;
            convex (convex hull s) /\
            (!x. x IN convex hull s ==> real_ge (a dot x) b) [282]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),3,182,181,189,188,187,186,184,277,281;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_INTER_SUPPORTING_HYPERPLANE_GE),3,182,181,189,188,187,186,184,277,282;
          convex hull s INTER {x | a dot x = b} face_of convex hull s [283]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),3,182,181,189,188,187,186,185,184,269,276;
          convex hull (s INTER {x | a dot x = b}) face_of convex hull s [284] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "convex hull (s INTER {x:real^3 | a dot x = b}) =\n        (convex hull s) INTER {x | a dot x = b}")
  SUBST1_TAC),3,182,181,189,188,187,186,185,184,268,283;
          f face_of convex hull s [285]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,182,181,189,188,187,186,185,184,284;
          s INTER {x | a dot x = b} SUBSET {x | a dot x = b} [286]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,182,181,189,188,187,186,185,184;
          s INTER {x | a dot x = b} SUBSET {x | a dot x = b} /\
          convex {x | a dot x = b} [287]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HYPERPLANE]),3,182,181,189,188,187,186,185,184,286;
          convex hull (s INTER {x | a dot x = b}) SUBSET
          {x | a dot x = b} [288]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),3,182,181,189,188,187,186,185,184,287;
          f SUBSET {x | a dot x = b} [289]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,182,181,189,188,187,186,185,184,288;
          int_le (aff_dim f) (aff_dim {x | a dot x = b}) [290]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),3,182,181,189,188,187,186,185,184,289;
          int_le (int_sub (int_of_num 3) (int_of_num 1)) (int_of_num 2) [291]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,182,181,189,188,187,186,185,184;
          int_le (aff_dim {x | a dot x = b}) (int_of_num 2) [292]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFF_DIM_HYPERPLANE; DIMINDEX_3]),3,182,181,189,188,187,186,185,184,291;
          int_le (aff_dim f) (aff_dim {x | a dot x = b}) /\
          int_le (aff_dim {x | a dot x = b}) (int_of_num 2) [293]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,290,292;
          ?y. int_le (aff_dim f) y /\ int_le y (int_of_num 2) [294]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "aff_dim {x:real^3 | a dot x = b}")),3,182,181,189,188,187,186,185,184,293;
          int_le (aff_dim f) (int_of_num 2) [295]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_TRANS),3,182,181,189,188,187,186,185,184,294;
          ~collinear {vec 0, vector_sub z x, vector_sub y x} [296]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM CROSS_EQ_0]),3,182,181,189,188,187,186,185,184;
          ~collinear {z, x, y} [297]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COLLINEAR_3]),3,182,181,189,188,187,186,185,184,296;
          ~collinear {x, y, z} [298]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "{x,y,z} = {z,x,y}")]),3,182,181,189,188,187,186,185,184,297;
          ~affine_dependent {x, y, z}
          ==> ~(y = z)
          ==> ~(x = z)
          ==> ~(x = y)
          ==> int_le (int_of_num 2) (aff_dim {x, y, z}) [299]
          proof
            assume ~affine_dependent {x, y, z} [300];
            assume ~(y = z) [301];
            assume ~(x = z) [302];
            assume ~(x = y) [303];
            int_le (int_of_num 2)
            (int_sub (int_of_num 3) (int_of_num 1)) [304]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_REDUCE_CONV),3,182,181,189,188,187,186,185,184,303,302,301,300;
            int_le (int_of_num 2)
            (int_sub
             (int_of_num (if x IN {y, z}
                          then if y IN {z}
                               then if z IN {} then 0 else SUC 0
                               else SUC (if z IN {} then 0 else SUC 0)
                          else SUC
                               (if y IN {z}
                                then if z IN {} then 0 else SUC 0
                                else SUC (if z IN {} then 0 else SUC 0))))
            (int_of_num 1)) [305]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH]),3,182,181,189,188,187,186,185,184,303,302,301,300,304;
            int_le (int_of_num 2)
            (int_sub (int_of_num (CARD {x, y, z})) (int_of_num 1)) [306]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),3,182,181,189,188,187,186,185,184,303,302,301,300,305;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFF_DIM_AFFINE_INDEPENDENT]),3,182,181,189,188,187,186,185,184,303,302,301,300,306;
          ~(x = y) /\
          ~(x = z) /\
          ~(y = z) /\
          ~affine_dependent {x, y, z}
          ==> int_le (int_of_num 2) (aff_dim {x, y, z}) [307]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,182,181,189,188,187,186,185,184,299;
          ~collinear {x, y, z}
          ==> int_le (int_of_num 2) (aff_dim {x, y, z}) [308]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_3_EQ_AFFINE_DEPENDENT; DE_MORGAN_THM]),3,182,181,189,188,187,186,185,184,307;
          int_le (int_of_num 2) (aff_dim {x, y, z}) [309]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~collinear{x:real^3,y,z}") MP_TAC),3,182,181,189,188,187,186,185,184,298,308;
          x IN s INTER {x | a dot x = b} [310]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INTER; IN_ELIM_THM]),3,182,181,189,188,187,186,185,184;
          x IN convex hull (s INTER {x | a dot x = b}) [311]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),3,182,181,189,188,187,186,185,184,310;
          a dot x = b
          ==> vector_sub z x cross vector_sub y x = a
          ==> a dot y = b [312]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),3,189,188,187,186,185,184;
          a dot y = b [313]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(z - x) cross (y - x) = a"; parse_term "(a:real^3) dot x = b"]),3,182,181,189,188,187,186,185,184,312;
          y IN s INTER {x | a dot x = b} [314]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INTER; IN_ELIM_THM]),3,182,181,189,188,187,186,185,184,313;
          y IN convex hull (s INTER {x | a dot x = b}) [315]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),3,182,181,189,188,187,186,185,184,314;
          a dot x = b
          ==> vector_sub z x cross vector_sub y x = a
          ==> a dot z = b [316]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),3,189,188,187,186,185,184;
          a dot z = b [317]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(z - x) cross (y - x) = a"; parse_term "(a:real^3) dot x = b"]),3,182,181,189,188,187,186,185,184,316;
          z IN s INTER {x | a dot x = b} [318]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INTER; IN_ELIM_THM]),3,182,181,189,188,187,186,185,184,317;
          z IN convex hull (s INTER {x | a dot x = b}) [319]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),3,182,181,189,188,187,186,185,184,318;
          x IN convex hull (s INTER {x | a dot x = b}) /\
          y IN convex hull (s INTER {x | a dot x = b}) /\
          z IN convex hull (s INTER {x | a dot x = b}) [320]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),3,182,181,189,188,187,186,185,184,311,315,319;
          x IN convex hull (s INTER {x | a dot x = b}) /\
          y IN convex hull (s INTER {x | a dot x = b}) /\
          z IN convex hull (s INTER {x | a dot x = b}) /\
          {} SUBSET convex hull (s INTER {x | a dot x = b}) [321]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EMPTY_SUBSET]),3,182,181,189,188,187,186,185,184,320;
          {x, y, z} SUBSET f [322]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INSERT_SUBSET]),3,182,181,189,188,187,186,185,184,321;
          int_le (aff_dim {x, y, z}) (aff_dim f) [323]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),3,182,181,189,188,187,186,185,184,322;
          int_le (int_of_num 2) (aff_dim {x, y, z}) /\
          int_le (aff_dim {x, y, z}) (aff_dim f) [324]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,309,323;
          ?y. int_le (int_of_num 2) y /\ int_le y (aff_dim f) [325]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "aff_dim {x:real^3,y,z}")),3,182,181,189,188,187,186,185,184,324;
          int_le (int_of_num 2) (aff_dim f) [326]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_TRANS),3,182,181,189,188,187,186,185,184,325;
          int_le (aff_dim f) (int_of_num 2) /\
          int_le (int_of_num 2) (aff_dim f) [327]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,295,326;
          aff_dim f = (int_of_num 2) [328]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_LE_ANTISYM]),3,182,181,189,188,187,186,185,184,327;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,182,181,189,188,187,186,185,184,285,328;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),3,182,181,183;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),3,180;
    !x y z.
    x IN s /\
    y IN s /\
    z IN s /\
    (let a = vector_sub z x cross vector_sub y x in
    ~(a = vec 0) /\
    (let b = a dot x in
    ((!w. w IN s ==> real_le (a dot w) b) \/
    (!w. w IN s ==> real_ge (a dot w) b)) /\
    f = convex hull (s INTER {x | a dot x = b})))
    ==> f face_of convex hull s /\ aff_dim f = (int_of_num 2) [329]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:real^3"; parse_term "y:real^3"; parse_term "z:real^3"]),3,179;
    (?x y z.
    x IN s /\
    y IN s /\
    z IN s /\
    (let a = vector_sub z x cross vector_sub y x in
    ~(a = vec 0) /\
    (let b = a dot x in
    ((!w. w IN s ==> real_le (a dot w) b) \/
    (!w. w IN s ==> real_ge (a dot w) b)) /\
    f = convex hull (s INTER {x | a dot x = b}))))
    ==> f face_of convex hull s /\ aff_dim f = (int_of_num 2) [330]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,329;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,178,330;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let COMPUTE_FACES_2_STEP_1 = Miz3_inline.prove
 (`!f v s t:real^3->bool.
       (?x y z. x IN (v INSERT s) /\ y IN (v INSERT s) /\ z IN (v INSERT s) /\
                let a = (z - x) cross (y - x) in
                ~(a = vec 0) /\
                let b = a dot x in
                ((!w. w IN t ==> a dot w <= b) \/
                 (!w. w IN t ==> a dot w >= b)) /\
                f = convex hull (t INTER {x | a dot x = b})) <=>
       (?y z. y IN s /\ z IN s /\
                let a = (z - v) cross (y - v) in
                ~(a = vec 0) /\
                let b = a dot v in
                ((!w. w IN t ==> a dot w <= b) \/
                 (!w. w IN t ==> a dot w >= b)) /\
                f = convex hull (t INTER {x | a dot x = b})) \/
       (?x y z. x IN s /\ y IN s /\ z IN s /\
                let a = (z - x) cross (y - x) in
                ~(a = vec 0) /\
                let b = a dot x in
                ((!w. w IN t ==> a dot w <= b) \/
                 (!w. w IN t ==> a dot w >= b)) /\
                f = convex hull (t INTER {x | a dot x = b}))`,
  ("@binding:100/platonic.ml:543:4:COMPUTE_FACES_2_STEP_1:0", {miz|!f v s t. ((exists x y z.
     x IN v INSERT s /\
     y IN v INSERT s /\
     z IN v INSERT s /\
     (let a = (z - x) cross (y - x) in
      ~(a = vec 0) /\
      (let b = a dot x in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))) <=>
(exists y z.
     y IN s /\
     z IN s /\
     (let a = (z - v) cross (y - v) in
      ~(a = vec 0) /\
      (let b = a dot v in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))) \/
(exists x y z.
     x IN s /\
     y IN s /\
     z IN s /\
     (let a = (z - x) cross (y - x) in
      ~(a = vec 0) /\
      (let b = a dot x in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))))
proof
  let f be real^3->bool;
  let v be real^3;
  let s t be real^3->bool;
  (forall x y z.
       ~((z - x) cross (y - x) = vec 0) /\
       (let b = ((z - x) cross (y - x)) dot x in
        ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
         (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
        f =
        convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
       ==> ~((y - x) cross (z - x) = vec 0) /\
           (let b = ((y - x) cross (z - x)) dot x in
            ((forall w. w IN t ==> ((y - x) cross (z - x)) dot w <= b) \/
             (forall w. w IN t ==> ((y - x) cross (z - x)) dot w >= b)) /\
            f =
            convex hull
            (t INTER {x' | ((y - x) cross (z - x)) dot x' = b}))) /\
  (forall x y z.
       ~((z - x) cross (y - x) = vec 0) /\
       (let b = ((z - x) cross (y - x)) dot x in
        ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
         (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
        f =
        convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
       ==> ~((z - y) cross (x - y) = vec 0) /\
           (let b = ((z - y) cross (x - y)) dot y in
            ((forall w. w IN t ==> ((z - y) cross (x - y)) dot w <= b) \/
             (forall w. w IN t ==> ((z - y) cross (x - y)) dot w >= b)) /\
            f =
            convex hull
            (t INTER {x' | ((z - y) cross (x - y)) dot x' = b}))) [sufficient4]
  proof
    thus forall x y z.
        ~((z - x) cross (y - x) = vec 0) /\
        (let b = ((z - x) cross (y - x)) dot x in
         ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
          (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
         f =
         convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
        ==> ~((y - x) cross (z - x) = vec 0) /\
            (let b = ((y - x) cross (z - x)) dot x in
             ((forall w. w IN t ==> ((y - x) cross (z - x)) dot w <= b) \/
              (forall w. w IN t ==> ((y - x) cross (z - x)) dot w >= b)) /\
             f =
             convex hull
             (t INTER {x' | ((y - x) cross (z - x)) dot x' = b}))
    proof
      let x y z be real^3;
      ~((z - x) cross (y - x) = vec 0) /\
      ((forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w <=
                ((z - x) cross (y - x)) dot x) \/
       (forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w >=
                ((z - x) cross (y - x)) dot x)) /\
      f =
      convex hull
      (t INTER
       {x' | ((z - x) cross (y - x)) dot x' = ((z - x) cross (y - x)) dot x})
      ==> ~(--((z - x) cross (y - x)) = vec 0) /\
          ((forall w.
                w IN t
                ==> --((z - x) cross (y - x)) dot w <=
                    --((z - x) cross (y - x)) dot x) \/
           (forall w.
                w IN t
                ==> --((z - x) cross (y - x)) dot w >=
                    --((z - x) cross (y - x)) dot x)) /\
          f =
          convex hull
          (t INTER
           {x' | --((z - x) cross (y - x)) dot x' =
                 --((z - x) cross (y - x)) dot x}) [sufficient9] by REWRITE_TAC [VECTOR_NEG_EQ_0; DOT_LNEG; REAL_EQ_NEG2; REAL_LE_NEG2; real_ge; DISJ_ACI];
      ~((z - x) cross (y - x) = vec 0) /\
      ((forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w <=
                ((z - x) cross (y - x)) dot x) \/
       (forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w >=
                ((z - x) cross (y - x)) dot x)) /\
      f =
      convex hull
      (t INTER
       {x' | ((z - x) cross (y - x)) dot x' = ((z - x) cross (y - x)) dot x})
      ==> ~((y - x) cross (z - x) = vec 0) /\
          ((forall w.
                w IN t
                ==> ((y - x) cross (z - x)) dot w <=
                    ((y - x) cross (z - x)) dot x) \/
           (forall w.
                w IN t
                ==> ((y - x) cross (z - x)) dot w >=
                    ((y - x) cross (z - x)) dot x)) /\
          f =
          convex hull
          (t INTER
           {x' | ((y - x) cross (z - x)) dot x' =
                 ((y - x) cross (z - x)) dot x}) [sufficient8] by MAP_EVERY ((o) SUBST1_TAC VEC3_RULE)
        [`(z - y) cross (x - y) = --((z - x) cross (y - x))`;
        `(y - x) cross (z - x) =  --((z - x) cross (y - x))`], sufficient9;
    qed by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient8;
    thus forall x y z.
        ~((z - x) cross (y - x) = vec 0) /\
        (let b = ((z - x) cross (y - x)) dot x in
         ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
          (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
         f =
         convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
        ==> ~((z - y) cross (x - y) = vec 0) /\
            (let b = ((z - y) cross (x - y)) dot y in
             ((forall w. w IN t ==> ((z - y) cross (x - y)) dot w <= b) \/
              (forall w. w IN t ==> ((z - y) cross (x - y)) dot w >= b)) /\
             f =
             convex hull
             (t INTER {x' | ((z - y) cross (x - y)) dot x' = b}))
    proof
      let x y z be real^3;
      ~((z - x) cross (y - x) = vec 0) /\
      ((forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w <=
                ((z - x) cross (y - x)) dot x) \/
       (forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot x <=
                ((z - x) cross (y - x)) dot w)) /\
      f =
      convex hull
      (t INTER
       {x' | ((z - x) cross (y - x)) dot x' = ((z - x) cross (y - x)) dot x})
      ==> ~((z - x) cross (y - x) = vec 0) /\
          ((forall w.
                w IN t
                ==> ((z - x) cross (y - x)) dot y <=
                    ((z - x) cross (y - x)) dot w) \/
           (forall w.
                w IN t
                ==> ((z - x) cross (y - x)) dot w <=
                    ((z - x) cross (y - x)) dot y)) /\
          f =
          convex hull
          (t INTER
           {x' | ((z - x) cross (y - x)) dot x' =
                 ((z - x) cross (y - x)) dot y}) [sufficient7] by REWRITE_TAC [DISJ_ACI; VEC3_RULE
        `((z - x) cross (y - x)) dot y = ((z - x) cross (y - x)) dot x`];
      ~((z - x) cross (y - x) = vec 0) /\
      ((forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w <=
                ((z - x) cross (y - x)) dot x) \/
       (forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w >=
                ((z - x) cross (y - x)) dot x)) /\
      f =
      convex hull
      (t INTER
       {x' | ((z - x) cross (y - x)) dot x' = ((z - x) cross (y - x)) dot x})
      ==> ~(--((z - x) cross (y - x)) = vec 0) /\
          ((forall w.
                w IN t
                ==> --((z - x) cross (y - x)) dot w <=
                    --((z - x) cross (y - x)) dot y) \/
           (forall w.
                w IN t
                ==> --((z - x) cross (y - x)) dot w >=
                    --((z - x) cross (y - x)) dot y)) /\
          f =
          convex hull
          (t INTER
           {x' | --((z - x) cross (y - x)) dot x' =
                 --((z - x) cross (y - x)) dot y}) [sufficient6] by REWRITE_TAC [VECTOR_NEG_EQ_0; DOT_LNEG; REAL_EQ_NEG2; REAL_LE_NEG2; real_ge], sufficient7;
      ~((z - x) cross (y - x) = vec 0) /\
      ((forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w <=
                ((z - x) cross (y - x)) dot x) \/
       (forall w.
            w IN t
            ==> ((z - x) cross (y - x)) dot w >=
                ((z - x) cross (y - x)) dot x)) /\
      f =
      convex hull
      (t INTER
       {x' | ((z - x) cross (y - x)) dot x' = ((z - x) cross (y - x)) dot x})
      ==> ~((z - y) cross (x - y) = vec 0) /\
          ((forall w.
                w IN t
                ==> ((z - y) cross (x - y)) dot w <=
                    ((z - y) cross (x - y)) dot y) \/
           (forall w.
                w IN t
                ==> ((z - y) cross (x - y)) dot w >=
                    ((z - y) cross (x - y)) dot y)) /\
          f =
          convex hull
          (t INTER
           {x' | ((z - y) cross (x - y)) dot x' =
                 ((z - y) cross (x - y)) dot y}) [sufficient5] by MAP_EVERY ((o) SUBST1_TAC VEC3_RULE)
        [`(z - y) cross (x - y) = --((z - x) cross (y - x))`;
        `(y - x) cross (z - x) =  --((z - x) cross (y - x))`], sufficient6;
    qed by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient5;
  end;
  (forall x y z.
       ~((z - x) cross (y - x) = vec 0) /\
       (let b = ((z - x) cross (y - x)) dot x in
        ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
         (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
        f =
        convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
       ==> ~((y - x) cross (z - x) = vec 0) /\
           (let b = ((y - x) cross (z - x)) dot x in
            ((forall w. w IN t ==> ((y - x) cross (z - x)) dot w <= b) \/
             (forall w. w IN t ==> ((y - x) cross (z - x)) dot w >= b)) /\
            f =
            convex hull
            (t INTER {x' | ((y - x) cross (z - x)) dot x' = b}))) /\
  (forall x y z.
       ~((z - x) cross (y - x) = vec 0) /\
       (let b = ((z - x) cross (y - x)) dot x in
        ((forall w. w IN t ==> ((z - x) cross (y - x)) dot w <= b) \/
         (forall w. w IN t ==> ((z - x) cross (y - x)) dot w >= b)) /\
        f =
        convex hull (t INTER {x' | ((z - x) cross (y - x)) dot x' = b}))
       ==> ~((z - y) cross (x - y) = vec 0) /\
           (let b = ((z - y) cross (x - y)) dot y in
            ((forall w. w IN t ==> ((z - y) cross (x - y)) dot w <= b) \/
             (forall w. w IN t ==> ((z - y) cross (x - y)) dot w >= b)) /\
            f =
            convex hull
            (t INTER {x' | ((z - y) cross (x - y)) dot x' = b}))) /\
  (forall x z.
       ~(~((z - x) cross (x - x) = vec 0) /\
         (let b = ((z - x) cross (x - x)) dot x in
          ((forall w. w IN t ==> ((z - x) cross (x - x)) dot w <= b) \/
           (forall w. w IN t ==> ((z - x) cross (x - x)) dot w >= b)) /\
          f =
          convex hull (t INTER {x' | ((z - x) cross (x - x)) dot x' = b})))) [sufficient3] by REWRITE_TAC [VECTOR_SUB_REFL; CROSS_0], sufficient4;
  (forall x y z.
       (let a = (z - x) cross (y - x) in
        ~(a = vec 0) /\
        (let b = a dot x in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))
       ==> (let a = (y - x) cross (z - x) in
            ~(a = vec 0) /\
            (let b = a dot x in
             ((forall w. w IN t ==> a dot w <= b) \/
              (forall w. w IN t ==> a dot w >= b)) /\
             f = convex hull (t INTER {x | a dot x = b})))) /\
  (forall x y z.
       (let a = (z - x) cross (y - x) in
        ~(a = vec 0) /\
        (let b = a dot x in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))
       ==> (let a = (z - y) cross (x - y) in
            ~(a = vec 0) /\
            (let b = a dot y in
             ((forall w. w IN t ==> a dot w <= b) \/
              (forall w. w IN t ==> a dot w >= b)) /\
             f = convex hull (t INTER {x | a dot x = b})))) /\
  (forall x z.
       ~(let a = (z - x) cross (x - x) in
         ~(a = vec 0) /\
         (let b = a dot x in
          ((forall w. w IN t ==> a dot w <= b) \/
           (forall w. w IN t ==> a dot w >= b)) /\
          f = convex hull (t INTER {x | a dot x = b})))) [sufficient2] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient3;
  (exists x y z.
       (x = v \/ x IN s) /\
       (y = v \/ y IN s) /\
       (z = v \/ z IN s) /\
       (let a = (z - x) cross (y - x) in
        ~(a = vec 0) /\
        (let b = a dot x in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) <=>
  (exists y z.
       y IN s /\
       z IN s /\
       (let a = (z - v) cross (y - v) in
        ~(a = vec 0) /\
        (let b = a dot v in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) \/
  (exists x y z.
       x IN s /\
       y IN s /\
       z IN s /\
       (let a = (z - x) cross (y - x) in
        ~(a = vec 0) /\
        (let b = a dot x in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) [sufficient] by MATCH_MP_TAC
    (MESON []
       `(!x y z. Q x y z ==> Q x z y) /\
          (!x y z. Q x y z ==> Q y x z) /\
          (!x z. ~(Q x x z))
          ==> ((?x y z. (x = v \/ P x) /\ (y = v \/ P y) /\ (z = v \/ P z) /\
               Q x y z) <=>
              (?y z. P y /\ P z /\ Q v y z) \/
              (?x y z. P x /\ P y /\ P z /\ Q x y z))`), sufficient2;
qed by REWRITE_TAC [IN_INSERT], sufficient;
|miz}));;

let COMPUTE_FACES_2_STEP_2 = Miz3_inline.prove
 (`!f u v s:real^3->bool.
         (?y z. y IN (u INSERT s) /\ z IN (u INSERT s) /\
                let a = (z - v) cross (y - v) in
                ~(a = vec 0) /\
                let b = a dot v in
                ((!w. w IN t ==> a dot w <= b) \/
                 (!w. w IN t ==> a dot w >= b)) /\
                f = convex hull (t INTER {x | a dot x = b})) <=>
         (?z. z IN s /\
              let a = (z - v) cross (u - v) in
              ~(a = vec 0) /\
              let b = a dot v in
              ((!w. w IN t ==> a dot w <= b) \/
               (!w. w IN t ==> a dot w >= b)) /\
              f = convex hull (t INTER {x | a dot x = b})) \/
         (?y z. y IN s /\ z IN s /\
                let a = (z - v) cross (y - v) in
                ~(a = vec 0) /\
                let b = a dot v in
                ((!w. w IN t ==> a dot w <= b) \/
                 (!w. w IN t ==> a dot w >= b)) /\
                f = convex hull (t INTER {x | a dot x = b}))`,
  ("@binding:100/platonic.ml:587:4:COMPUTE_FACES_2_STEP_2:0", {miz|parameter t be real^3->bool;
!f u v s. ((exists y z.
     y IN u INSERT s /\
     z IN u INSERT s /\
     (let a = (z - v) cross (y - v) in
      ~(a = vec 0) /\
      (let b = a dot v in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))) <=>
(exists z.
     z IN s /\
     (let a = (z - v) cross (u - v) in
      ~(a = vec 0) /\
      (let b = a dot v in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))) \/
(exists y z.
     y IN s /\
     z IN s /\
     (let a = (z - v) cross (y - v) in
      ~(a = vec 0) /\
      (let b = a dot v in
       ((forall w. w IN t ==> a dot w <= b) \/
        (forall w. w IN t ==> a dot w >= b)) /\
       f = convex hull (t INTER {x | a dot x = b})))))
proof
  let f be real^3->bool;
  let u v be real^3;
  let s be real^3->bool;
  forall x y.
      ~((y - v) cross (x - v) = vec 0) /\
      (let b = ((y - v) cross (x - v)) dot v in
       ((forall w. w IN t ==> ((y - v) cross (x - v)) dot w <= b) \/
        (forall w. w IN t ==> ((y - v) cross (x - v)) dot w >= b)) /\
       f =
       convex hull (t INTER {x' | ((y - v) cross (x - v)) dot x' = b}))
      ==> ~((x - v) cross (y - v) = vec 0) /\
          (let b = ((x - v) cross (y - v)) dot v in
           ((forall w. w IN t ==> ((x - v) cross (y - v)) dot w <= b) \/
            (forall w. w IN t ==> ((x - v) cross (y - v)) dot w >= b)) /\
           f =
           convex hull
           (t INTER {x' | ((x - v) cross (y - v)) dot x' = b})) [sufficient4]
  proof
    let x y be real^3;
    ~((y - v) cross (x - v) = vec 0) /\
    ((forall w.
          w IN t
          ==> ((y - v) cross (x - v)) dot w <=
              ((y - v) cross (x - v)) dot v) \/
     (forall w.
          w IN t
          ==> ((y - v) cross (x - v)) dot w >=
              ((y - v) cross (x - v)) dot v)) /\
    f =
    convex hull
    (t INTER
     {x' | ((y - v) cross (x - v)) dot x' = ((y - v) cross (x - v)) dot v})
    ==> ~(--((y - v) cross (x - v)) = vec 0) /\
        ((forall w.
              w IN t
              ==> --((y - v) cross (x - v)) dot w <=
                  --((y - v) cross (x - v)) dot v) \/
         (forall w.
              w IN t
              ==> --((y - v) cross (x - v)) dot w >=
                  --((y - v) cross (x - v)) dot v)) /\
        f =
        convex hull
        (t INTER
         {x' | --((y - v) cross (x - v)) dot x' =
               --((y - v) cross (x - v)) dot v}) [sufficient6] by REWRITE_TAC [VECTOR_NEG_EQ_0; DOT_LNEG; REAL_EQ_NEG2; REAL_LE_NEG2; real_ge; DISJ_ACI];
    ~((y - v) cross (x - v) = vec 0) /\
    ((forall w.
          w IN t
          ==> ((y - v) cross (x - v)) dot w <=
              ((y - v) cross (x - v)) dot v) \/
     (forall w.
          w IN t
          ==> ((y - v) cross (x - v)) dot w >=
              ((y - v) cross (x - v)) dot v)) /\
    f =
    convex hull
    (t INTER
     {x' | ((y - v) cross (x - v)) dot x' = ((y - v) cross (x - v)) dot v})
    ==> ~((x - v) cross (y - v) = vec 0) /\
        ((forall w.
              w IN t
              ==> ((x - v) cross (y - v)) dot w <=
                  ((x - v) cross (y - v)) dot v) \/
         (forall w.
              w IN t
              ==> ((x - v) cross (y - v)) dot w >=
                  ((x - v) cross (y - v)) dot v)) /\
        f =
        convex hull
        (t INTER
         {x' | ((x - v) cross (y - v)) dot x' =
               ((x - v) cross (y - v)) dot v}) [sufficient5] by SUBST1_TAC
      (VEC3_RULE `(x - v) cross (y - v) = --((y - v) cross (x - v))`), sufficient6;
  qed by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient5;
  (forall x y.
       ~((y - v) cross (x - v) = vec 0) /\
       (let b = ((y - v) cross (x - v)) dot v in
        ((forall w. w IN t ==> ((y - v) cross (x - v)) dot w <= b) \/
         (forall w. w IN t ==> ((y - v) cross (x - v)) dot w >= b)) /\
        f =
        convex hull (t INTER {x' | ((y - v) cross (x - v)) dot x' = b}))
       ==> ~((x - v) cross (y - v) = vec 0) /\
           (let b = ((x - v) cross (y - v)) dot v in
            ((forall w. w IN t ==> ((x - v) cross (y - v)) dot w <= b) \/
             (forall w. w IN t ==> ((x - v) cross (y - v)) dot w >= b)) /\
            f =
            convex hull
            (t INTER {x' | ((x - v) cross (y - v)) dot x' = b}))) /\
  (forall x.
       ~(~((x - v) cross (x - v) = vec 0) /\
         (let b = ((x - v) cross (x - v)) dot v in
          ((forall w. w IN t ==> ((x - v) cross (x - v)) dot w <= b) \/
           (forall w. w IN t ==> ((x - v) cross (x - v)) dot w >= b)) /\
          f =
          convex hull (t INTER {x' | ((x - v) cross (x - v)) dot x' = b})))) [sufficient3] by REWRITE_TAC [CROSS_REFL], sufficient4;
  (forall x y.
       (let a = (y - v) cross (x - v) in
        ~(a = vec 0) /\
        (let b = a dot v in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))
       ==> (let a = (x - v) cross (y - v) in
            ~(a = vec 0) /\
            (let b = a dot v in
             ((forall w. w IN t ==> a dot w <= b) \/
              (forall w. w IN t ==> a dot w >= b)) /\
             f = convex hull (t INTER {x | a dot x = b})))) /\
  (forall x.
       ~(let a = (x - v) cross (x - v) in
         ~(a = vec 0) /\
         (let b = a dot v in
          ((forall w. w IN t ==> a dot w <= b) \/
           (forall w. w IN t ==> a dot w >= b)) /\
          f = convex hull (t INTER {x | a dot x = b})))) [sufficient2] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), sufficient3;
  (exists y z.
       (y = u \/ y IN s) /\
       (z = u \/ z IN s) /\
       (let a = (z - v) cross (y - v) in
        ~(a = vec 0) /\
        (let b = a dot v in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) <=>
  (exists z.
       z IN s /\
       (let a = (z - v) cross (u - v) in
        ~(a = vec 0) /\
        (let b = a dot v in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) \/
  (exists y z.
       y IN s /\
       z IN s /\
       (let a = (z - v) cross (y - v) in
        ~(a = vec 0) /\
        (let b = a dot v in
         ((forall w. w IN t ==> a dot w <= b) \/
          (forall w. w IN t ==> a dot w >= b)) /\
         f = convex hull (t INTER {x | a dot x = b})))) [sufficient] by MATCH_MP_TAC
    (MESON []
       `(!x y. Q x y ==> Q y x) /\
          (!x. ~(Q x x))
          ==> ((?y z. (y = u \/ P y) /\ (z = u \/ P z) /\
               Q y z) <=>
              (?z. P z /\ Q u z) \/
              (?y z. P y /\ P z /\ Q y z))`), sufficient2;
qed by REWRITE_TAC [IN_INSERT], sufficient;
|miz}));;

let COMPUTE_FACES_TAC =
  let lemma = prove
   (`(x INSERT s) INTER {x | P x} =
                        if P x then x INSERT (s INTER {x | P x})
                        else s INTER {x | P x}`,
    COND_CASES_TAC THEN ASM SET_TAC[]) in
  SIMP_TAC[COMPUTE_FACES_2; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[COMPUTE_FACES_2_STEP_1] THEN
  REWRITE_TAC[COMPUTE_FACES_2_STEP_2] THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN
  REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_CROSS_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_EQ_0_CONV) THEN
  REWRITE_TAC[real_ge] THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_DOT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_LE_CONV) THEN
  REWRITE_TAC[INSERT_AC] THEN REWRITE_TAC[DISJ_ACI] THEN
  REPEAT(CHANGED_TAC
   (ONCE_REWRITE_TAC[lemma] THEN
    CONV_TAC(ONCE_DEPTH_CONV
     (LAND_CONV VECTOR3_DOT_CONV THENC REAL_RAT5_EQ_CONV))) THEN
    REWRITE_TAC[]) THEN
  REWRITE_TAC[INTER_EMPTY] THEN
  REWRITE_TAC[INSERT_AC] THEN REWRITE_TAC[DISJ_ACI];;

(* ------------------------------------------------------------------------- *)
(* Apply this to our standard Platonic solids to derive facets.              *)
(* Note: this is quite slow and can take a couple of hours.                  *)
(* ------------------------------------------------------------------------- *)

let TETRAHEDRON_FACETS = time Miz3_inline.prove
 (`!f:real^3->bool.
        f face_of std_tetrahedron /\ aff_dim f = &2 <=>
        f = convex hull {vector[-- &1; -- &1; &1], vector[-- &1; &1; -- &1], vector[&1; -- &1; -- &1]} \/
        f = convex hull {vector[-- &1; -- &1; &1], vector[-- &1; &1; -- &1], vector[&1; &1; &1]} \/
        f = convex hull {vector[-- &1; -- &1; &1], vector[&1; -- &1; -- &1], vector[&1; &1; &1]} \/
        f = convex hull {vector[-- &1; &1; -- &1], vector[&1; -- &1; -- &1], vector[&1; &1; &1]}`,
  ("@binding:100/platonic.ml:658:4:TETRAHEDRON_FACETS:0", {miz|!f. (f face_of std_tetrahedron /\ aff_dim f = &2 <=>
f =
convex hull
{vector [-- &1; -- &1; &1], vector [-- &1; &1; -- &1],
 vector [&1; -- &1; -- &1]} \/
f =
convex hull
{vector [-- &1; -- &1; &1], vector [-- &1; &1; -- &1],
 vector [&1; &1; &1]} \/
f =
convex hull
{vector [-- &1; -- &1; &1], vector [&1; -- &1; -- &1],
 vector [&1; &1; &1]} \/
f =
convex hull
{vector [-- &1; &1; -- &1], vector [&1; -- &1; -- &1],
 vector [&1; &1; &1]})
proof
  let f be real^3->bool;
qed by (REWRITE_TAC [std_tetrahedron] THEN COMPUTE_FACES_TAC);
|miz}));;

let CUBE_FACETS = time Miz3_inline.prove
 (`!f:real^3->bool.
        f face_of std_cube /\ aff_dim f = &2 <=>
        f = convex hull {vector[-- &1; -- &1; -- &1], vector[-- &1; -- &1; &1], vector[-- &1; &1; -- &1], vector[-- &1; &1; &1]} \/
        f = convex hull {vector[-- &1; -- &1; -- &1], vector[-- &1; -- &1; &1], vector[&1; -- &1; -- &1], vector[&1; -- &1; &1]} \/
        f = convex hull {vector[-- &1; -- &1; -- &1], vector[-- &1; &1; -- &1], vector[&1; -- &1; -- &1], vector[&1; &1; -- &1]} \/
        f = convex hull {vector[-- &1; -- &1; &1], vector[-- &1; &1; &1], vector[&1; -- &1; &1], vector[&1; &1; &1]} \/
        f = convex hull {vector[-- &1; &1; -- &1], vector[-- &1; &1; &1], vector[&1; &1; -- &1], vector[&1; &1; &1]} \/
        f = convex hull {vector[&1; -- &1; -- &1], vector[&1; -- &1; &1], vector[&1; &1; -- &1], vector[&1; &1; &1]}`,
  ("@binding:100/platonic.ml:667:4:CUBE_FACETS:0", {miz|!f. (f face_of std_cube /\ aff_dim f = &2 <=>
f =
convex hull
{vector [-- &1; -- &1; -- &1], vector [-- &1; -- &1; &1],
 vector [-- &1; &1; -- &1], vector [-- &1; &1; &1]} \/
f =
convex hull
{vector [-- &1; -- &1; -- &1], vector [-- &1; -- &1; &1],
 vector [&1; -- &1; -- &1], vector [&1; -- &1; &1]} \/
f =
convex hull
{vector [-- &1; -- &1; -- &1], vector [-- &1; &1; -- &1],
 vector [&1; -- &1; -- &1], vector [&1; &1; -- &1]} \/
f =
convex hull
{vector [-- &1; -- &1; &1], vector [-- &1; &1; &1],
 vector [&1; -- &1; &1], vector [&1; &1; &1]} \/
f =
convex hull
{vector [-- &1; &1; -- &1], vector [-- &1; &1; &1],
 vector [&1; &1; -- &1], vector [&1; &1; &1]} \/
f =
convex hull
{vector [&1; -- &1; -- &1], vector [&1; -- &1; &1],
 vector [&1; &1; -- &1], vector [&1; &1; &1]})
proof
  let f be real^3->bool;
qed by (REWRITE_TAC [std_cube] THEN COMPUTE_FACES_TAC);
|miz}));;

let OCTAHEDRON_FACETS = time Miz3_inline.prove
 (`!f:real^3->bool.
        f face_of std_octahedron /\ aff_dim f = &2 <=>
        f = convex hull {vector[-- &1; &0; &0], vector[&0; -- &1; &0], vector[&0; &0; -- &1]} \/
        f = convex hull {vector[-- &1; &0; &0], vector[&0; -- &1; &0], vector[&0; &0; &1]} \/
        f = convex hull {vector[-- &1; &0; &0], vector[&0; &1; &0], vector[&0; &0; -- &1]} \/
        f = convex hull {vector[-- &1; &0; &0], vector[&0; &1; &0], vector[&0; &0; &1]} \/
        f = convex hull {vector[&1; &0; &0], vector[&0; -- &1; &0], vector[&0; &0; -- &1]} \/
        f = convex hull {vector[&1; &0; &0], vector[&0; -- &1; &0], vector[&0; &0; &1]} \/
        f = convex hull {vector[&1; &0; &0], vector[&0; &1; &0], vector[&0; &0; -- &1]} \/
        f = convex hull {vector[&1; &0; &0], vector[&0; &1; &0], vector[&0; &0; &1]}`,
  ("@binding:100/platonic.ml:678:4:OCTAHEDRON_FACETS:0", {miz|!f. (f face_of std_octahedron /\ aff_dim f = &2 <=>
f =
convex hull
{vector [-- &1; &0; &0], vector [&0; -- &1; &0], vector [&0; &0; -- &1]} \/
f =
convex hull
{vector [-- &1; &0; &0], vector [&0; -- &1; &0], vector [&0; &0; &1]} \/
f =
convex hull
{vector [-- &1; &0; &0], vector [&0; &1; &0], vector [&0; &0; -- &1]} \/
f =
convex hull
{vector [-- &1; &0; &0], vector [&0; &1; &0], vector [&0; &0; &1]} \/
f =
convex hull
{vector [&1; &0; &0], vector [&0; -- &1; &0], vector [&0; &0; -- &1]} \/
f =
convex hull
{vector [&1; &0; &0], vector [&0; -- &1; &0], vector [&0; &0; &1]} \/
f =
convex hull
{vector [&1; &0; &0], vector [&0; &1; &0], vector [&0; &0; -- &1]} \/
f =
convex hull
{vector [&1; &0; &0], vector [&0; &1; &0], vector [&0; &0; &1]})
proof
  let f be real^3->bool;
qed by (REWRITE_TAC [std_octahedron] THEN COMPUTE_FACES_TAC);
|miz}));;

let ICOSAHEDRON_FACETS = time Miz3_inline.prove
 (`!f:real^3->bool.
        f face_of std_icosahedron /\ aff_dim f = &2 <=>
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1], vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1], vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1], vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1], vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1], vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1], vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1], vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1], vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1], vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1], vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1], vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&1; &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt(&5)]}`,
  ("@binding:100/platonic.ml:691:4:ICOSAHEDRON_FACETS:0", {miz|!f.
    (f face_of std_icosahedron /\ aff_dim f = (int_of_num 2)) =
    (f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     f =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]}) [1]
proof
  let f be real^3->bool;
  (f face_of
   convex hull
   {vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)]} /\
   aff_dim f = (int_of_num 2)) =
  (f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); real_neg (real_of_num 1)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
     (sqrt (real_of_num 5)))]} \/
   f =
   convex hull
   {vector
    [real_neg (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5))); (real_of_num 0)],
    vector
    [(real_of_num 0); (real_of_num 1);
     real_add (real_div (real_of_num 1) (real_of_num 2))
     (real_mul (real_div (real_of_num 1) (real_of_num 2))
     (sqrt (real_of_num 5)))]}) [2] by COMPUTE_FACES_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STD_ICOSAHEDRON]),2;
|miz}));;

let DODECAHEDRON_FACETS = time prove
 (`!f:real^3->bool.
        f face_of std_dodecahedron /\ aff_dim f = &2 <=>
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[-- &1; -- &1; -- &1], vector[-- &1; -- &1; &1]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[-- &1; &1; -- &1], vector[-- &1; &1; &1]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[-- &1; -- &1; &1], vector[-- &1; &1; &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[-- &1; -- &1; -- &1], vector[-- &1; &1; -- &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[-- &1; -- &1; -- &1], vector[&1; -- &1; -- &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[-- &1; -- &1; &1], vector[&1; -- &1; &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&1; -- &1; -- &1], vector[&1; -- &1; &1]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[-- &1; &1; -- &1], vector[&1; &1; -- &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[-- &1; &1; &1], vector[&1; &1; &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5); &0], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&1; &1; -- &1], vector[&1; &1; &1]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; -- &1 / &2 + &1 / &2 * sqrt(&5)], vector[&1; -- &1; &1], vector[&1; &1; &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); &1 / &2 + &1 / &2 * sqrt(&5)]} \/
        f = convex hull {vector[&1 / &2 + &1 / &2 * sqrt(&5); &0; &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&1; -- &1; -- &1], vector[&1; &1; -- &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt(&5); -- &1 / &2 + -- &1 / &2 * sqrt(&5)]}`,
  GEN_TAC THEN REWRITE_TAC[STD_DODECAHEDRON] THEN COMPUTE_FACES_TAC);;

(* ------------------------------------------------------------------------- *)
(* Given a coplanar set, return a hyperplane containing it.                  *)
(* Maps term s to theorem |- !x. x IN s ==> n dot x = d                      *)
(* Currently assumes |s| >= 3 but it would be trivial to do other cases.     *)
(* ------------------------------------------------------------------------- *)

let COPLANAR_HYPERPLANE_RULE =
  let rec allsets m l =
    if m = 0 then [[]] else
    match l with
      [] -> []
    | h::t -> map (fun g -> h::g) (allsets (m - 1) t) @ allsets m t in
  let mk_sub = mk_binop `(-):real^3->real^3->real^3`
  and mk_cross = mk_binop `cross`
  and mk_dot = mk_binop `(dot):real^3->real^3->real`
  and zerovec_tm = `vector[&0;&0;&0]:real^3`
  and template = `(!x:real^3. x IN s ==> n dot x = d)`
  and s_tm = `s:real^3->bool`
  and n_tm = `n:real^3`
  and d_tm = `d:real` in
  let mk_normal [x;y;z] = mk_cross (mk_sub y x) (mk_sub z x) in
  let eval_normal t =
    (BINOP_CONV VECTOR3_SUB_CONV THENC VECTOR3_CROSS_CONV) (mk_normal t) in
  let check_normal t =
    let th = eval_normal t in
    let n = rand(concl th) in
    if n = zerovec_tm then failwith "check_normal" else n in
  fun tm ->
    let s = dest_setenum tm in
    if length s < 3 then failwith "COPLANAR_HYPERPLANE_RULE: trivial" else
    let n = tryfind check_normal (allsets 3 s) in
    let d = rand(concl(VECTOR3_DOT_CONV(mk_dot n (hd s)))) in
    let ptm = vsubst [tm,s_tm; n,n_tm; d,d_tm] template in
    EQT_ELIM
    ((REWRITE_CONV[FORALL_IN_INSERT; NOT_IN_EMPTY] THENC
      DEPTH_BINOP_CONV `/\`
       (LAND_CONV VECTOR3_DOT_CONV THENC REAL_RAT5_EQ_CONV) THENC
      GEN_REWRITE_CONV DEPTH_CONV [AND_CLAUSES]) ptm);;

(* ------------------------------------------------------------------------- *)
(* Explicit computation of edges, assuming hyperplane containing the set.    *)
(* ------------------------------------------------------------------------- *)

let COMPUTE_FACES_1 = Miz3_inline.prove
 (`!s:real^3->bool n d.
        (!x. x IN s ==> n dot x = d)
        ==> FINITE s /\ ~(n = vec 0)
            ==> !f. f face_of (convex hull s) /\ aff_dim f = &1 <=>
                    ?x y. x IN s /\ y IN s /\
                          let a = n cross (y - x) in
                          ~(a = vec 0) /\
                          let b = a dot x in
                          ((!w. w IN s ==> a dot w <= b) \/
                           (!w. w IN s ==> a dot w >= b)) /\
                          f = convex hull (s INTER {x | a dot x = b})`,
  ("@binding:100/platonic.ml:776:4:COMPUTE_FACES_1:0", {miz|!s n d.
    (!x. x IN s ==> n dot x = d)
    ==> FINITE s /\ ~(n = vec 0)
    ==> (!f.
             (f face_of convex hull s /\ aff_dim f = (int_of_num 1)) =
             (?x y.
                  x IN s /\
                  y IN s /\
                  (let a = n cross vector_sub y x in
                   ~(a = vec 0) /\
                   (let b = a dot x in
                    ((!w. w IN s ==> real_le (a dot w) b) \/
                     (!w. w IN s ==> real_ge (a dot w) b)) /\
                    f = convex hull (s INTER {x | a dot x = b}))))) [1]
proof
  !d s n.
      (!x. x IN s ==> n dot x = d)
      ==> FINITE s /\ ~(n = vec 0)
      ==> (!f.
               (f face_of convex hull s /\ aff_dim f = (int_of_num 1)) =
               (?x y.
                    x IN s /\
                    y IN s /\
                    (let a = n cross vector_sub y x in
                     ~(a = vec 0) /\
                     (let b = a dot x in
                      ((!w. w IN s ==> real_le (a dot w) b) \/
                       (!w. w IN s ==> real_ge (a dot w) b)) /\
                      f = convex hull (s INTER {x | a dot x = b}))))) [2]
  proof
    let d be real;
    let s be real^3->bool;
    let n be real^3;
    (!x. x IN s ==> n dot x = d)
    ==> FINITE s /\ ~(n = vec 0)
    ==> (!f.
    (f face_of convex hull s /\ aff_dim f = (int_of_num 1)) =
    (?x y.
        x IN s /\
        y IN s /\
        (let a = n cross vector_sub y x in
         ~(a = vec 0) /\
         (let b = a dot x in
          ((!w. w IN s ==> real_le (a dot w) b) \/
           (!w. w IN s ==> real_ge (a dot w) b)) /\
          f = convex hull (s INTER {x | a dot x = b}))))) [3]
    proof
      assume !x. x IN s ==> n dot x = d [4];
      ~(n = vec 0)
      ==> FINITE s
      ==> (!f.
               (f face_of convex hull s /\ aff_dim f = (int_of_num 1)) =
               (?x y.
                    x IN s /\
                    y IN s /\
                    (let a = n cross vector_sub y x in
                     ~(a = vec 0) /\
                     (let b = a dot x in
                      ((!w. w IN s ==> real_le (a dot w) b) \/
                       (!w. w IN s ==> real_ge (a dot w) b)) /\
                      f = convex hull (s INTER {x | a dot x = b}))))) [5]
      proof
        assume ~(n = vec 0) [6];
        assume FINITE s [7];
        !f.
            (f face_of convex hull s /\ aff_dim f = (int_of_num 1)) =
            (?x y.
                 x IN s /\
                 y IN s /\
                 (let a = n cross vector_sub y x in
                  ~(a = vec 0) /\
                  (let b = a dot x in
                   ((!w. w IN s ==> real_le (a dot w) b) \/
                    (!w. w IN s ==> real_ge (a dot w) b)) /\
                   f = convex hull (s INTER {x | a dot x = b})))) [8]
        proof
          let f be real^3->bool;
          aff_dim f = (int_of_num 1)
          ==> f face_of convex hull s
          ==> (?x y.
                   x IN s /\
                   y IN s /\
                   (let a = n cross vector_sub y x in
                    ~(a = vec 0) /\
                    (let b = a dot x in
                     ((!w. w IN s ==> real_le (a dot w) b) \/
                      (!w. w IN s ==> real_ge (a dot w) b)) /\
                     f = convex hull (s INTER {x | a dot x = b})))) [9]
          proof
            assume aff_dim f = (int_of_num 1) [10];
            assume f face_of convex hull s [11];
            compact s /\ f face_of convex hull s [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_IMP_COMPACT]),4,7,6,11,10;
            ?t. t SUBSET s /\ f = convex hull t [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_CONVEX_HULL_SUBSET),4,7,6,11,10,12;
            !t.
                t SUBSET s /\ f = convex hull t
                ==> (?x y.
                         x IN s /\
                         y IN s /\
                         (let a = n cross vector_sub y x in
                          ~(a = vec 0) /\
                          (let b = a dot x in
                           ((!w. w IN s ==> real_le (a dot w) b) \/
                            (!w. w IN s ==> real_ge (a dot w) b)) /\
                           f = convex hull (s INTER {x | a dot x = b})))) [14]
            proof
              let t be real^3->bool;
              t SUBSET s
              ==> aff_dim (convex hull t) = (int_of_num 1)
              ==> convex hull t face_of convex hull s
              ==> (?x y.
                       x IN s /\
                       y IN s /\
                       (let a = n cross vector_sub y x in
                        ~(a = vec 0) /\
                        (let b = a dot x in
                         ((!w. w IN s ==> real_le (a dot w) b) \/
                          (!w. w IN s ==> real_ge (a dot w) b)) /\
                         convex hull t =
                         convex hull (s INTER {x | a dot x = b})))) [15]
              proof
                assume t SUBSET s [16];
                assume aff_dim (convex hull t) = (int_of_num 1) [17];
                assume convex hull t face_of convex hull s [18];
                t SUBSET s
                ==> aff_dim t = (int_of_num 1)
                ==> (?x y.
                         x IN s /\
                         y IN s /\
                         (let a = n cross vector_sub y x in
                          ~(a = vec 0) /\
                          (let b = a dot x in
                           ((!w. w IN s ==> real_le (a dot w) b) \/
                            (!w. w IN s ==> real_ge (a dot w) b)) /\
                           convex hull t =
                           convex hull (s INTER {x | a dot x = b})))) [19]
                proof
                  assume t SUBSET s [20];
                  assume aff_dim t = (int_of_num 1) [21];
                  !u.
                      affine hull u = affine hull t
                      ==> u SUBSET t
                      ==> ~affine_dependent u
                      ==> (?x y.
                               x IN s /\
                               y IN s /\
                               (let a = n cross vector_sub y x in
                                ~(a = vec 0) /\
                                (let b = a dot x in
                                 ((!w. w IN s ==> real_le (a dot w) b) \/
                                  (!w. w IN s ==> real_ge (a dot w) b)) /\
                                 convex hull t =
                                 convex hull
                                 (s INTER {x | a dot x = b})))) [22]
                  proof
                    let u be real^3->bool;
                    assume affine hull u = affine hull t [23];
                    assume u SUBSET t [24];
                    assume ~affine_dependent u [25];
                    aff_dim u = (int_of_num 1) [26]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFF_DIM_AFFINE_HULL]),4,7,6,18,21,20,25,24,23;
                    aff_dim u =
                    int_sub (int_of_num (CARD u)) (int_of_num 1) [27]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFF_DIM_UNIQUE]),4,7,6,18,21,20,25,24,23;
                    aff_dim u = (int_of_num 1) /\
                    aff_dim u =
                    int_sub (int_of_num (CARD u)) (int_of_num 1) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,18,21,20,25,24,23,26,27;
                    (int_of_num (CARD u)) = (int_of_num 2) [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "aff_dim(u:real^3->bool) = &1 /\\ aff_dim u = &(CARD u) - &1\n        ==> &(CARD u):int = &2"))),4,7,6,18,21,20,25,24,23,28;
                    CARD u = 2 [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_EQ]),4,7,6,18,21,20,25,24,23,29;
                    u HAS_SIZE 2 [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; AFFINE_INDEPENDENT_IMP_FINITE]),4,7,6,18,21,20,25,24,23,30;
                    !x y.
                        ~(x = y) /\ u = {x, y}
                        ==> (?x y.
                                 x IN s /\
                                 y IN s /\
                                 (let a = n cross vector_sub y x in
                                  ~(a = vec 0) /\
                                  (let b = a dot x in
                                   ((!w.
                                         w IN s ==> real_le (a dot w) b) \/
                                    (!w.
                                         w IN s ==> real_ge (a dot w) b)) /\
                                   convex hull t =
                                   convex hull
                                   (s INTER {x | a dot x = b})))) [32]
                    proof
                      let x y be real^3;
                      ~(x = y)
                      ==> affine hull {x, y} = affine hull t
                      ==> {x, y} SUBSET t
                      ==> ~affine_dependent {x, y}
                      ==> (?x y.
                               x IN s /\
                               y IN s /\
                               (let a = n cross vector_sub y x in
                                ~(a = vec 0) /\
                                (let b = a dot x in
                                 ((!w. w IN s ==> real_le (a dot w) b) \/
                                  (!w. w IN s ==> real_ge (a dot w) b)) /\
                                 convex hull t =
                                 convex hull
                                 (s INTER {x | a dot x = b})))) [33]
                      proof
                        assume ~(x = y) [34];
                        assume affine hull {x, y} = affine hull t [35];
                        assume {x, y} SUBSET t [36];
                        assume ~affine_dependent {x, y} [37];
                        x IN s /\ y IN s [38]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,35,34;
                        y IN s
                        ==> x IN s
                        ==> (let a = n cross vector_sub y x in
                             ~(a = vec 0) /\
                             (let b = a dot x in
                              ((!w. w IN s ==> real_le (a dot w) b) \/
                               (!w. w IN s ==> real_ge (a dot w) b)) /\
                              convex hull t =
                              convex hull (s INTER {x | a dot x = b}))) [39]
                        proof
                          assume y IN s [40];
                          assume x IN s [41];
                          !a b.
                              a dot x = b
                              ==> n cross vector_sub y x = a
                              ==> ~(a = vec 0) /\
                                  ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [42]
                          proof
                            let a be real^3;
                            let b be real;
                            assume a dot x = b [43];
                            assume n cross vector_sub y x = a [44];
                            ~(a = vec 0)
                            ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                 (!w. w IN s ==> real_ge (a dot w) b)) /\
                                convex hull t =
                                convex hull (s INTER {x | a dot x = b}) [45]
                            proof
                              assume ~(a = vec 0) [46];
                              a dot x = b
                              ==> n cross vector_sub y x = a
                              ==> a dot y = b [47]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),4,7,6,18,21,20,37,36,35,34,41,40,46;
                              a dot y = b [48]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "n cross (y - x) = a"; parse_term "(a:real^3) dot x = b"]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,47;
                              a dot y = b
                              ==> ((!w. w IN s ==> real_le (a dot w) b) \/
                                   (!w. w IN s ==> real_ge (a dot w) b)) /\
                                  convex hull t =
                                  convex hull
                                  (s INTER {x | a dot x = b}) [49]
                              proof
                                assume a dot y = b [50];
                                !b' a'.
                                    convex hull s SUBSET
                                    {x | real_le (a' dot x) b'} /\
                                    convex hull t =
                                    convex hull s INTER
                                    {x | a' dot x = b'} /\
                                    (~(convex hull t = {}) /\
                                     ~(convex hull t = convex hull s)
                                     ==> ~(a' = vec 0)) /\
                                    (!w.
                                         w IN
                                         affine hull (convex hull s) /\
                                         ~(convex hull t =
                                           convex hull s)
                                         ==> vector_add w a' IN
                                             affine hull
                                             (convex hull s))
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [51]
                                proof
                                  let b' be real;
                                  let a' be real^3;
                                  x IN t [52]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50;
                                  x IN convex hull t [53]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,52;
                                  ?x. x IN convex hull t [54]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real^3")),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,53;
                                  ~(convex hull t = {}) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,54;
                                  ~(convex hull t = {})
                                  ==> convex hull s SUBSET
                                      {x | real_le (a' dot x) b'} /\
                                      convex hull t =
                                      convex hull s INTER
                                      {x | a' dot x = b'} /\
                                      (~(convex hull t = {}) /\
                                       ~(convex hull t = convex hull s)
                                       ==> ~(a' = vec 0)) /\
                                      (!w.
                                           w IN
                                           affine hull (convex hull s) /\
                                           ~(convex hull t =
                                             convex hull s)
                                           ==> vector_add w a' IN
                                               affine hull
                                               (convex hull s))
                                  ==> ((!w.
                                            w IN s
                                            ==> real_le (a dot w) b) \/
                                       (!w.
                                            w IN s
                                            ==> real_ge (a dot w) b)) /\
                                      convex hull t =
                                      convex hull
                                      (s INTER {x | a dot x = b}) [56]
                                  proof
                                    assume ~(convex hull t = {}) [57];
                                    convex hull t = convex hull s
                                    ==> convex hull s SUBSET
                                        {x | real_le (a' dot x) b'} /\
                                        convex hull t =
                                        convex hull s INTER
                                        {x | a' dot x = b'} /\
                                        (~(convex hull t =
                                           convex hull s)
                                         ==> ~(a' = vec 0)) /\
                                        (!w.
                                             w IN
                                             affine hull
                                             (convex hull s) /\
                                             ~(convex hull t =
                                               convex hull s)
                                             ==> vector_add w a' IN
                                                 affine hull
                                                 (convex hull s))
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [58]
                                    proof
                                      assume convex hull t =
                                             convex hull s [59];
                                      affine hull {x, y} =
                                      affine hull (convex hull t)
                                      ==> convex hull s SUBSET
                                          {x | real_le (a' dot x) b'} /\
                                          convex hull s =
                                          convex hull s INTER
                                          {x | a' dot x = b'}
                                      ==> ((!w.
                                                w IN s
                                                ==> real_le (a dot w) b) \/
                                           (!w.
                                                w IN s
                                                ==> real_ge (a dot w) b)) /\
                                          convex hull s =
                                          convex hull
                                          (s INTER {x | a dot x = b}) [60]
                                      proof
                                        assume affine hull {x, y} =
                                               affine hull
                                               (convex hull t) [61];
                                        convex hull t = convex hull s
                                        ==> affine hull {x, y} =
                                            affine hull (convex hull s)
                                        ==> ~(convex hull s = {})
                                        ==> a dot y = b
                                        ==> ~(a = vec 0)
                                        ==> a dot x = b
                                        ==> n cross vector_sub y x = a
                                        ==> y IN s
                                        ==> x IN s
                                        ==> ~(x = y)
                                        ==> {x, y} SUBSET t
                                        ==> ~affine_dependent {x, y}
                                        ==> t SUBSET s
                                        ==> aff_dim t = (int_of_num 1)
                                        ==> convex hull s face_of
                                            convex hull s
                                        ==> convex hull s SUBSET
                                            {x | real_le (a' dot x) b'} /\
                                            convex hull s =
                                            convex hull s INTER
                                            {x | a' dot x = b'}
                                        ==> ((!w.
                                                  w IN s
                                                  ==> real_le (a dot w)
                                                      b) \/
                                             (!w.
                                                  w IN s
                                                  ==> real_ge (a dot w)
                                                      b)) /\
                                            convex hull s =
                                            convex hull
                                            (s INTER {x | a dot x = b}) [62]
                                        proof
                                          assume convex hull t =
                                                 convex hull s [63];
                                          assume affine hull {x, y} =
                                                 affine hull
                                                 (convex hull s) [64];
                                          assume ~(convex hull s = {}) [65];
                                          assume a dot y = b [66];
                                          assume ~(a = vec 0) [67];
                                          assume a dot x = b [68];
                                          assume n cross vector_sub y x =
                                                 a [69];
                                          assume y IN s [70];
                                          assume x IN s [71];
                                          assume ~(x = y) [72];
                                          assume {x, y} SUBSET t [73];
                                          assume ~affine_dependent
                                                  {x, y} [74];
                                          assume t SUBSET s [75];
                                          assume aff_dim t =
                                                 (int_of_num 1) [76];
                                          assume convex hull s face_of
                                                 convex hull s [77];
                                          convex hull t = convex hull s
                                          ==> affine hull {x, y} =
                                              affine hull s
                                          ==> convex hull s SUBSET
                                              {x | real_le (a' dot x)
                                                   b'} /\
                                              convex hull s =
                                              convex hull s INTER
                                              {x | a' dot x = b'}
                                          ==> ((!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) \/
                                               (!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)) /\
                                              convex hull s =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [78]
                                          proof
                                            assume convex hull t =
                                                   convex hull s [79];
                                            assume affine hull {x, y} =
                                                   affine hull s [80];
                                            convex hull s SUBSET
                                            {x | a' dot x = b'}
                                            ==> convex hull s SUBSET
                                                {x | real_le (a' dot x)
                                                     b'}
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [81]
                                            proof
                                              assume convex hull s SUBSET
                                                     {x | a' dot x = b'} [82];
                                              assume convex hull s SUBSET
                                                     {x | real_le
                                                          (a' dot x)
                                                          b'} [83];
                                              {x, y} SUBSET
                                              {x | a dot x = b} [84]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,79,83,82;
                                              {x, y} SUBSET
                                              {x | a dot x = b} /\
                                              affine {x | a dot x = b} [85]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFFINE_HYPERPLANE]),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,79,83,82,84;
                                              affine hull {x, y} SUBSET
                                              {x | a dot x = b} [86]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,79,83,82,85;
                                              affine hull s SUBSET
                                              {x | a dot x = b} [87]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,86;
                                              s SUBSET affine hull s /\
                                              affine hull s SUBSET
                                              {x | a dot x = b} [88]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,87;
                                              ?t.
                                                  s SUBSET t /\
                                                  t SUBSET
                                                  {x | a dot x = b} [89]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "affine hull s:real^3->bool")),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,88;
                                              s SUBSET
                                              {x | a dot x = b} [90]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,89;
                                              s SUBSET
                                              {x | a dot x = b}
                                              ==> ((!w.
                                                        w IN s
                                                        ==> real_le
                                                            (a dot w)
                                                            b) \/
                                                   (!w.
                                                        w IN s
                                                        ==> real_ge
                                                            (a dot w)
                                                            b)) /\
                                                  convex hull s =
                                                  convex hull
                                                  (s INTER
                                                   {x | a dot x = b}) [91]
                                              proof
                                                assume s SUBSET
                                                       {x | a dot x = b} [92];
                                                (!x.
                                                     x IN s
                                                     ==> a dot x = b)
                                                ==> (!x.
                                                         x IN
                                                         convex hull s
                                                         ==> a' dot x =
                                                             b')
                                                ==> (!x.
                                                         x IN
                                                         convex hull s
                                                         ==> real_le
                                                             (a' dot x)
                                                             b')
                                                ==> convex hull t =
                                                    convex hull s
                                                ==> affine hull {x, y} =
                                                    affine hull s
                                                ==> ~(convex hull s =
                                                      {})
                                                ==> a dot y = b
                                                ==> ~(a = vec 0)
                                                ==> a dot x = b
                                                ==> n cross
                                                    vector_sub y x =
                                                    a
                                                ==> y IN s
                                                ==> x IN s
                                                ==> ~(x = y)
                                                ==> (!x'.
                                                         x' IN {x, y}
                                                         ==> x' IN t)
                                                ==> ~affine_dependent
                                                     {x, y}
                                                ==> (!x.
                                                         x IN t
                                                         ==> x IN s)
                                                ==> (!w.
                                                         w IN s
                                                         ==> real_le
                                                             (a dot w)
                                                             b) \/
                                                    (!w.
                                                         w IN s
                                                         ==> real_ge
                                                             (a dot w)
                                                             b) [93]
                                                proof
                                                  assume !x.
                                                             x IN s
                                                             ==> 
                                                             a dot x =
                                                             b [94];
                                                  assume !x.
                                                             x IN
                                                             convex hull
                                                             s
                                                             ==> 
                                                             a' dot x =
                                                             b' [95];
                                                  assume !x.
                                                             x IN
                                                             convex hull
                                                             s
                                                             ==> 
                                                             real_le
                                                             (a' dot x)
                                                             b' [96];
                                                  assume convex hull t =
                                                         convex hull s [97];
                                                  assume affine hull
                                                         {x, y} =
                                                         affine hull s [98];
                                                  assume ~(convex hull
                                                           s =
                                                           {}) [99];
                                                  assume a dot y = b [100];
                                                  assume ~(a = vec 0) [101];
                                                  assume a dot x = b [102];
                                                  assume n cross
                                                         vector_sub y x =
                                                         a [103];
                                                  assume y IN s [104];
                                                  assume x IN s [105];
                                                  assume ~(x = y) [106];
                                                  assume !x'.
                                                             x' IN
                                                             {x, y}
                                                             ==> 
                                                             x' IN
                                                             t [107];
                                                  assume ~affine_dependent
                                                          {x, y} [108];
                                                  assume !x.
                                                             x IN t
                                                             ==> 
                                                             x IN s [109];
                                                qed
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [real_ge; REAL_LE_REFL]),4,7,6,77,76,109,108,107,106,105,104,103,102,101,100,99,98,97,96,95,94;
                                                (!w.
                                                     w IN s
                                                     ==> real_le
                                                         (a dot w)
                                                         b) \/
                                                (!w.
                                                     w IN s
                                                     ==> real_ge
                                                         (a dot w)
                                                         b) [110]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_ELIM_THM])),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,92,93;
                                                s =
                                                s INTER
                                                {x | a dot x = b} [111]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,92;
                                                convex hull s =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [112]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,92,111;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,92,110,112;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s SUBSET {x:real^3 | a dot x = b}") ASSUME_TAC),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,83,82,90,91;
                                            convex hull s SUBSET
                                            {x | real_le (a' dot x) b'} /\
                                            convex hull s SUBSET
                                            {x | a' dot x = b'}
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [113]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,81;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "s = s INTER t <=> s SUBSET t")]),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,80,79,113;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFFINE_HULL_CONVEX_HULL])),4,7,6,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,78;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "convex hull t:real^3->bool = convex hull s")
  (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,59,61,62;
                                      convex hull s SUBSET
                                      {x | real_le (a' dot x) b'} /\
                                      convex hull s =
                                      convex hull s INTER
                                      {x | a' dot x = b'}
                                      ==> ((!w.
                                                w IN s
                                                ==> real_le (a dot w) b) \/
                                           (!w.
                                                w IN s
                                                ==> real_ge (a dot w) b)) /\
                                          convex hull s =
                                          convex hull
                                          (s INTER {x | a dot x = b}) [114]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ASSUME_TAC (GEN_REWRITE_RULE RAND_CONV [GSYM AFFINE_HULL_CONVEX_HULL]))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,59,60;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,59,114;
                                    ~(convex hull t = convex hull s)
                                    ==> convex hull s SUBSET
                                        {x | real_le (a' dot x) b'} /\
                                        convex hull t =
                                        convex hull s INTER
                                        {x | a' dot x = b'} /\
                                        (~(convex hull t =
                                           convex hull s)
                                         ==> ~(a' = vec 0)) /\
                                        (!w.
                                             w IN
                                             affine hull
                                             (convex hull s) /\
                                             ~(convex hull t =
                                               convex hull s)
                                             ==> vector_add w a' IN
                                                 affine hull
                                                 (convex hull s))
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [115]
                                    proof
                                      assume ~(convex hull t =
                                               convex hull s) [116];
                                      (!w.
                                           w IN
                                           affine hull (convex hull s)
                                           ==> vector_add w a' IN
                                               affine hull
                                               (convex hull s))
                                      ==> ~(a' = vec 0)
                                      ==> convex hull t =
                                          convex hull s INTER
                                          {x | a' dot x = b'}
                                      ==> convex hull s SUBSET
                                          {x | real_le (a' dot x) b'}
                                      ==> ((!w.
                                                w IN s
                                                ==> real_le (a dot w) b) \/
                                           (!w.
                                                w IN s
                                                ==> real_ge (a dot w) b)) /\
                                          convex hull t =
                                          convex hull
                                          (s INTER {x | a dot x = b}) [117]
                                      proof
                                        assume !w.
                                                   w IN
                                                   affine hull
                                                   (convex hull s)
                                                   ==> vector_add w a' IN
                                                       affine hull
                                                       (convex hull s) [118];
                                        assume ~(a' = vec 0) [119];
                                        assume convex hull t =
                                               convex hull s INTER
                                               {x | a' dot x = b'} [120];
                                        assume convex hull s SUBSET
                                               {x | real_le (a' dot x)
                                                    b'} [121];
                                        (!w.
                                             w IN affine hull s
                                             ==> vector_add w a' IN
                                                 affine hull s)
                                        ==> ((!w.
                                                  w IN s
                                                  ==> real_le (a dot w)
                                                      b) \/
                                             (!w.
                                                  w IN s
                                                  ==> real_ge (a dot w)
                                                      b)) /\
                                            convex hull t =
                                            convex hull
                                            (s INTER {x | a dot x = b}) [122]
                                        proof
                                          assume !w.
                                                     w IN affine hull s
                                                     ==> vector_add w
                                                         a' IN
                                                         affine hull s [123];
                                          y IN t [124]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123;
                                          y IN convex hull t [125]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,124;
                                          x IN convex hull t /\
                                          y IN convex hull t [126]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,53,125;
                                          x IN convex hull t /\
                                          y IN convex hull t
                                          ==> x IN
                                              ({x | a dot x = b} INTER
                                               {x | a' dot x = b'}) INTER
                                              {x | n dot x = d} /\
                                              y IN
                                              ({x | a dot x = b} INTER
                                               {x | a' dot x = b'}) INTER
                                              {x | n dot x = d} [127]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123;
                                          x IN
                                          ({x | a dot x = b} INTER
                                           {x | a' dot x = b'}) INTER
                                          {x | n dot x = d} /\
                                          y IN
                                          ({x | a dot x = b} INTER
                                           {x | a' dot x = b'}) INTER
                                          {x | n dot x = d} [128]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(x:real^3) IN convex hull t /\\ y IN convex hull t") MP_TAC),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,126,127;
                                          {x, y} SUBSET
                                          ({x | a dot x = b} INTER
                                           {x | a' dot x = b'}) INTER
                                          {x | n dot x = d} [129]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_INTER; INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM]),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,128;
                                          int_le (aff_dim {x, y})
                                          (aff_dim
                                          (({x | a dot x = b} INTER
                                            {x | a' dot x = b'}) INTER
                                           {x | n dot x = d})) [130]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,129;
                                          int_le
                                          (aff_dim
                                          (affine hull {x, y}))
                                          (aff_dim
                                          (({x | a dot x = b} INTER
                                            {x | a' dot x = b'}) INTER
                                           {x | n dot x = d})) [131]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFF_DIM_AFFINE_HULL]),4,7,6,18,21,20,37,36,34,41,40,44,43,46,50,57,116,121,120,119,123,130;
                                          int_le
                                          (aff_dim (affine hull t))
                                          (aff_dim
                                          (({x | a dot x = b} INTER
                                            {x | a' dot x = b'}) INTER
                                           {x | n dot x = d})) [132]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SYM th])),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,131;
                                          int_le (aff_dim t)
                                          (aff_dim
                                          (({x | a dot x = b} INTER
                                            {x | a' dot x = b'}) INTER
                                           {x | n dot x = d})) [133]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM AFF_DIM_AFFINE_HULL]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,132;
                                          {x | a dot x = b} SUBSET
                                          {v' | a' dot v' = b'}
                                          ==> int_le (int_of_num 1)
                                              (if ({x | a dot x = b} INTER
                                                   {x | a' dot x = b'}) INTER
                                                  {v' | n dot v' = d} =
                                                  {}
                                               then int_neg
                                                    (int_of_num 1)
                                               else if {x | a dot x = b} INTER
                                                       {x | a' dot x =
                                                            b'} SUBSET
                                                       {v' | n dot v' =
                                                             d}
                                                    then if {x | 
                                                            a dot x =
                                                            b} INTER
                                                            {v' | 
                                                            a' dot v' =
                                                            b'} =
                                                            {}
                                                         then int_neg
                                                              (int_of_num 1)
                                                         else if 
                                                             {x | 
                                                             a dot x =
                                                             b} SUBSET
                                                             {v' | 
                                                             a' dot v' =
                                                             b'}
                                                              then 
                                                             int_sub
                                                             (int_of_num 3)
                                                             (int_of_num 1)
                                                              else 
                                                             int_sub
                                                             (int_sub
                                                              (int_of_num 3)
                                                             (int_of_num 1))
                                                             (int_of_num 1)
                                                    else int_sub
                                                         (if {x | 
                                                             a dot x =
                                                             b} INTER
                                                             {v' | 
                                                             a' dot v' =
                                                             b'} =
                                                             {}
                                                          then 
                                                         int_neg
                                                         (int_of_num 1)
                                                          else 
                                                         if {x | 
                                                            a dot x =
                                                            b} SUBSET
                                                            {v' | 
                                                            a' dot v' =
                                                            b'}
                                                         then int_sub
                                                              (int_of_num 3)
                                                              (int_of_num 1)
                                                         else int_sub
                                                              (
                                                              int_sub
                                                              (int_of_num 3)
                                                              (int_of_num 1))
                                                              (int_of_num 1))
                                                         (int_of_num 1))
                                          ==> ((!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) \/
                                               (!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)) /\
                                              convex hull s INTER
                                              {x | a' dot x = b'} =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [134]
                                          proof
                                            assume {x | a dot x = b} SUBSET
                                                   {v' | a' dot v' = b'} [135];
                                            {v' | a' dot v' = b'} =
                                            {v' | a dot v' = b}
                                            ==> (!w.
                                                     w IN affine hull s
                                                     ==> vector_add w
                                                         a' IN
                                                         affine hull s)
                                            ==> ~(a' = vec 0)
                                            ==> convex hull t =
                                                convex hull s INTER
                                                {v' | a dot v' = b}
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {v' | a dot v' = b} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [136]
                                            proof
                                              assume {v' | a' dot v' =
                                                           b'} =
                                                     {v' | a dot v' = b} [137];
                                              assume !w.
                                                         w IN
                                                         affine hull s
                                                         ==> vector_add
                                                             w
                                                             a' IN
                                                             affine hull
                                                             s [138];
                                              assume ~(a' = vec 0) [139];
                                              assume convex hull t =
                                                     convex hull s INTER
                                                     {v' | a dot v' = b} [140];
                                              !v u.
                                                  v IN s /\
                                                  real_lt (a dot v) b
                                                  ==> u IN s /\
                                                      real_lt b
                                                      (a dot u)
                                                  ==> F [141]
                                              proof
                                                let v u be real^3;
                                                assume v IN s /\
                                                       real_lt
                                                       (a dot v)
                                                       b [142];
                                                assume u IN s /\
                                                       real_lt b
                                                       (a dot u) [143];
                                                u IN convex hull s /\
                                                v IN convex hull s [144]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HULL_INC]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142;
                                                u IN convex hull s /\
                                                v IN convex hull s
                                                ==> real_le (a' dot u)
                                                    b' /\
                                                    real_le (a' dot v)
                                                    b' [145]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142;
                                                real_le (a' dot u) b' /\
                                                real_le (a' dot v) b' [146]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(u:real^3) IN convex hull s /\\ v IN convex hull s") MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,144,145;
                                                (u IN
                                                 {x | real_le
                                                      (a' dot x)
                                                      b'} /\
                                                 ~(u IN
                                                   {x | a dot x = b})) /\
                                                v IN
                                                {x | real_le (a' dot x)
                                                     b'} /\
                                                ~(v IN
                                                  {x | a dot x = b}) [147]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; REAL_LT_IMP_NE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,146;
                                                (u IN
                                                 {x | real_le
                                                      (a' dot x)
                                                      b'} /\
                                                 ~(u IN
                                                   {x | a' dot x = b'})) /\
                                                v IN
                                                {x | real_le (a' dot x)
                                                     b'} /\
                                                ~(v IN
                                                  {x | a' dot x = b'}) [148]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,147;
                                                (real_le (a' dot u) b' /\
                                                 ~(a' dot u = b')) /\
                                                real_le (a' dot v) b' /\
                                                ~(a' dot v = b') [149]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "f x <= b /\\ ~(f x = b) <=>\n                    x IN {x | f x <= b} /\\ ~(x IN {x | f x = b})")]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,148;
                                                real_lt (a' dot u) b' /\
                                                real_lt (a' dot v) b' [150]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_LE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,149;
                                                real_lt (a' dot u) b' /\
                                                real_lt (a' dot v) b'
                                                ==> F [151]
                                                proof
                                                  assume real_lt
                                                         (a' dot u)
                                                         b' /\
                                                         real_lt
                                                         (a' dot v)
                                                         b' [152];
                                                  connected
                                                  (closed_segment
                                                  [u,v]) /\
                                                  v IN
                                                  closed_segment [u,v] /\
                                                  u IN
                                                  closed_segment [u,v] /\
                                                  real_le (a dot v) b /\
                                                  real_le b (a dot u) [153]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ENDS_IN_SEGMENT; CONNECTED_SEGMENT; REAL_LT_IMP_LE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152;
                                                  ?x y.
                                                      connected
                                                      (closed_segment
                                                      [u,v]) /\
                                                      x IN
                                                      closed_segment
                                                      [u,v] /\
                                                      y IN
                                                      closed_segment
                                                      [u,v] /\
                                                      real_le (a dot x)
                                                      b /\
                                                      real_le b
                                                      (a dot y) [154]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "v:real^3"; parse_term "u:real^3"]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,153;
                                                  ?w.
                                                      w IN
                                                      closed_segment
                                                      [u,v] /\
                                                      a dot w = b [155]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONNECTED_IVT_HYPERPLANE),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,154;
                                                  ?w.
                                                      w IN
                                                      closed_segment
                                                      [u,v] /\
                                                      w IN
                                                      {w | a dot w = b} [156]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,155;
                                                  ?w.
                                                      w IN
                                                      closed_segment
                                                      [u,v] /\
                                                      w IN
                                                      {w | a' dot w =
                                                           b'} [157]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,156;
                                                  !u'.
                                                      real_le u'
                                                      (real_of_num 1)
                                                      ==> real_le
                                                          (real_of_num 0)
                                                          u'
                                                      ==> real_add
                                                          (real_mul
                                                           (real_sub
                                                            (real_of_num 1)
                                                           u')
                                                          (a' dot u))
                                                          (real_mul u'
                                                          (a' dot v)) =
                                                          b'
                                                      ==> F [158]
                                                  proof
                                                    let u' be real;
                                                    assume real_le u'
                                                           (real_of_num 1) [159];
                                                    assume real_le
                                                           (real_of_num 0)
                                                           u' [160];
                                                    real_lt (a' dot u)
                                                    b' /\
                                                    real_lt (a' dot v)
                                                    b' /\
                                                    real_le
                                                    (real_of_num 0)
                                                    (real_sub
                                                     (real_of_num 1)
                                                    u') /\
                                                    real_le
                                                    (real_of_num 0)
                                                    u' /\
                                                    real_add
                                                    (real_sub
                                                     (real_of_num 1)
                                                    u')
                                                    u' =
                                                    (real_of_num 1) [161]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,160,159;
                                                    real_lt
                                                    (real_add
                                                     (real_mul
                                                      (real_sub
                                                       (real_of_num 1)
                                                      u')
                                                     (a' dot u))
                                                    (real_mul u'
                                                    (a' dot v)))
                                                    b' [162]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONVEX_BOUND_LT),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,160,159,161;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a < b ==> a = b ==> F"))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,160,159,162;
                                                  ~(?u'.
                                                        (real_le
                                                         (real_of_num 0)
                                                         u' /\
                                                         real_le u'
                                                         (real_of_num 1)) /\
                                                        real_add
                                                        (real_mul
                                                         (real_sub
                                                          (real_of_num 1)
                                                         u')
                                                        (a' dot u))
                                                        (real_mul u'
                                                        (a' dot v)) =
                                                        b') [163]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,158;
                                                  ~(?u'.
                                                        real_le
                                                        (real_of_num 0)
                                                        u' /\
                                                        real_le u'
                                                        (real_of_num 1) /\
                                                        (?w.
                                                             w =
                                                             vector_add
                                                             (real_sub
                                                              (real_of_num 1)
                                                              u' %
                                                              u)
                                                             (u' % v) /\
                                                             a' dot w =
                                                             b')) [164]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2; DOT_RADD; DOT_RMUL; CONJ_ASSOC]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,163;
                                                  ~(?u' w.
                                                        (real_le
                                                         (real_of_num 0)
                                                         u' /\
                                                         real_le u'
                                                         (real_of_num 1) /\
                                                         w =
                                                         vector_add
                                                         (real_sub
                                                          (real_of_num 1)
                                                          u' %
                                                          u)
                                                         (u' % v)) /\
                                                        a' dot w = b') [165]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,164;
                                                  ~(?w u'.
                                                        (real_le
                                                         (real_of_num 0)
                                                         u' /\
                                                         real_le u'
                                                         (real_of_num 1) /\
                                                         w =
                                                         vector_add
                                                         (real_sub
                                                          (real_of_num 1)
                                                          u' %
                                                          u)
                                                         (u' % v)) /\
                                                        a' dot w = b') [166]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,165;
                                                  (?w.
                                                       w IN
                                                       closed_segment
                                                       [u,v] /\
                                                       w IN
                                                       {w | a' dot w =
                                                            b'})
                                                  ==> F [167]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT; IN_ELIM_THM; LEFT_AND_EXISTS_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,166;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?w:real^3. w IN segment[u,v] /\\ w IN {w | a' dot w = b'}")
  MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,152,157,167;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a':real^3) dot u < b' /\\ a' dot v < b'")
  ASSUME_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,143,142,150,151;
                                              ~((?w.
                                                     w IN s /\
                                                     real_lt b
                                                     (a dot w)) /\
                                                (?w.
                                                     w IN s /\
                                                     real_lt (a dot w)
                                                     b)) [168]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "u:real^3"))
     (X_CHOOSE_TAC (parse_term "v:real^3")))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,141;
                                              ~(!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) /\
                                              ~(!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)
                                              ==> F [169]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; real_ge; REAL_NOT_LE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,168;
                                              (!w.
                                                   w IN s
                                                   ==> real_le
                                                       (a dot w)
                                                       b) \/
                                              (!w.
                                                   w IN s
                                                   ==> real_ge
                                                       (a dot w)
                                                       b) [170]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p /\\ ~q ==> F) ==> p \\/ q"))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,169;
                                              convex hull t SUBSET
                                              {x | a dot x = b} [171]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137;
                                              t SUBSET convex hull t /\
                                              convex hull t SUBSET
                                              {x | a dot x = b} [172]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HULL_SUBSET]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,171;
                                              ?t'.
                                                  t SUBSET t' /\
                                                  t' SUBSET
                                                  {x | a dot x = b} [173]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull t:real^3->bool")),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,172;
                                              t SUBSET
                                              {x | a dot x = b} [174]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,173;
                                              t SUBSET s /\
                                              t SUBSET
                                              {x | a dot x = b} [175]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,174;
                                              t SUBSET
                                              s INTER {x | a dot x = b} [176]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_INTER]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,175;
                                              convex hull t SUBSET
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [177]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MONO),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,176;
                                              convex hull
                                              {x | a dot x = b} =
                                              {v' | a dot v' = b} [178]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONVEX_HULL_EQ; CONVEX_HYPERPLANE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137;
                                              convex hull
                                              {x | a dot x = b} SUBSET
                                              {v' | a dot v' = b} [179]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s = t ==> s SUBSET t"))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,178;
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              convex hull
                                              {x | a dot x = b} /\
                                              convex hull
                                              {x | a dot x = b} SUBSET
                                              {v' | a dot v' = b} [180]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,179;
                                              ?t.
                                                  convex hull
                                                  (s INTER
                                                   {x | a dot x = b}) SUBSET
                                                  t /\
                                                  t SUBSET
                                                  {v' | a dot v' = b} [181]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull {x:real^3 | a dot x = b}")),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,180;
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              {v' | a dot v' = b} [182]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,181;
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              convex hull s /\
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              {v' | a dot v' = b} [183]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,182;
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              convex hull t [184]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTER]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,183;
                                              convex hull t SUBSET
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) /\
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) SUBSET
                                              convex hull t [185]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,177,184;
                                              convex hull t =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [186]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,185;
                                              convex hull s INTER
                                              {v' | a dot v' = b} =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [187]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,186;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,140,139,138,137,170,187;
                                            {v' | a' dot v' = b'} =
                                            {v' | a dot v' = b}
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [188]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,136;
                                            {v' | a dot v' = b} =
                                            {v' | a' dot v' = b'}
                                            ==> int_le (int_of_num 1)
                                                (if ({x | a dot x = b} INTER
                                                     {x | a' dot x = b'}) INTER
                                                    {v' | n dot v' = d} =
                                                    {}
                                                 then int_neg
                                                      (int_of_num 1)
                                                 else if {x | a dot x =
                                                              b} INTER
                                                         {x | a' dot x =
                                                              b'} SUBSET
                                                         {v' | 
                                                         n dot v' =
                                                         d}
                                                      then if {x | 
                                                              a dot x =
                                                              b} INTER
                                                              {v' | 
                                                              a' dot v' =
                                                              b'} =
                                                              {}
                                                           then 
                                                          int_neg
                                                          (int_of_num 1)
                                                           else 
                                                          int_sub
                                                          (int_of_num 3)
                                                          (int_of_num 1)
                                                      else int_sub
                                                           (if 
                                                           {x | 
                                                           a dot x =
                                                           b} INTER
                                                           {v' | 
                                                           a' dot v' =
                                                           b'} =
                                                           {}
                                                            then 
                                                           int_neg
                                                           (int_of_num 1)
                                                            else 
                                                           int_sub
                                                           (int_of_num 3)
                                                           (int_of_num 1))
                                                           (int_of_num 1))
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [189]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (DISCH_THEN (K ALL_TAC)) (MP_TAC (SYM th)))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,188;
                                            {v' | a dot v' = b} = {} \/
                                            {v' | a' dot v' = b'} =
                                            (:real^3) \/
                                            {v' | a dot v' = b} =
                                            {v' | a' dot v' = b'}
                                            ==> int_le (int_of_num 1)
                                                (if ({x | a dot x = b} INTER
                                                     {x | a' dot x = b'}) INTER
                                                    {v' | n dot v' = d} =
                                                    {}
                                                 then int_neg
                                                      (int_of_num 1)
                                                 else if {x | a dot x =
                                                              b} INTER
                                                         {x | a' dot x =
                                                              b'} SUBSET
                                                         {v' | 
                                                         n dot v' =
                                                         d}
                                                      then if {x | 
                                                              a dot x =
                                                              b} INTER
                                                              {v' | 
                                                              a' dot v' =
                                                              b'} =
                                                              {}
                                                           then 
                                                          int_neg
                                                          (int_of_num 1)
                                                           else 
                                                          int_sub
                                                          (int_of_num 3)
                                                          (int_of_num 1)
                                                      else int_sub
                                                           (if 
                                                           {x | 
                                                           a dot x =
                                                           b} INTER
                                                           {v' | 
                                                           a' dot v' =
                                                           b'} =
                                                           {}
                                                            then 
                                                           int_neg
                                                           (int_of_num 1)
                                                            else 
                                                           int_sub
                                                           (int_of_num 3)
                                                           (int_of_num 1))
                                                           (int_of_num 1))
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [190]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HYPERPLANE_EQ_EMPTY; HYPERPLANE_EQ_UNIV]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,189;
                                            int_le (int_of_num 1)
                                            (if ({x | a dot x = b} INTER
                                                 {x | a' dot x = b'}) INTER
                                                {v' | n dot v' = d} =
                                                {}
                                             then int_neg
                                                  (int_of_num 1)
                                             else if {x | a dot x = b} INTER
                                                     {x | a' dot x = b'} SUBSET
                                                     {v' | n dot v' = d}
                                                  then if {x | 
                                                          a dot x =
                                                          b} INTER
                                                          {v' | 
                                                          a' dot v' =
                                                          b'} =
                                                          {}
                                                       then int_neg
                                                            (int_of_num 1)
                                                       else int_sub
                                                            (int_of_num 3)
                                                            (int_of_num 1)
                                                  else int_sub
                                                       (if {x | 
                                                           a dot x =
                                                           b} INTER
                                                           {v' | 
                                                           a' dot v' =
                                                           b'} =
                                                           {}
                                                        then int_neg
                                                             (int_of_num 1)
                                                        else int_sub
                                                             (int_of_num 3)
                                                             (int_of_num 1))
                                                       (int_of_num 1))
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [191]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET_HYPERPLANES]))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,135,190;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,135,191;
                                          ~({x | a dot x = b} SUBSET
                                            {v' | a' dot v' = b'})
                                          ==> int_le (int_of_num 1)
                                              (if ({x | a dot x = b} INTER
                                                   {x | a' dot x = b'}) INTER
                                                  {v' | n dot v' = d} =
                                                  {}
                                               then int_neg
                                                    (int_of_num 1)
                                               else if {x | a dot x = b} INTER
                                                       {x | a' dot x =
                                                            b'} SUBSET
                                                       {v' | n dot v' =
                                                             d}
                                                    then if {x | 
                                                            a dot x =
                                                            b} INTER
                                                            {v' | 
                                                            a' dot v' =
                                                            b'} =
                                                            {}
                                                         then int_neg
                                                              (int_of_num 1)
                                                         else if 
                                                             {x | 
                                                             a dot x =
                                                             b} SUBSET
                                                             {v' | 
                                                             a' dot v' =
                                                             b'}
                                                              then 
                                                             int_sub
                                                             (int_of_num 3)
                                                             (int_of_num 1)
                                                              else 
                                                             int_sub
                                                             (int_sub
                                                              (int_of_num 3)
                                                             (int_of_num 1))
                                                             (int_of_num 1)
                                                    else int_sub
                                                         (if {x | 
                                                             a dot x =
                                                             b} INTER
                                                             {v' | 
                                                             a' dot v' =
                                                             b'} =
                                                             {}
                                                          then 
                                                         int_neg
                                                         (int_of_num 1)
                                                          else 
                                                         if {x | 
                                                            a dot x =
                                                            b} SUBSET
                                                            {v' | 
                                                            a' dot v' =
                                                            b'}
                                                         then int_sub
                                                              (int_of_num 3)
                                                              (int_of_num 1)
                                                         else int_sub
                                                              (
                                                              int_sub
                                                              (int_of_num 3)
                                                              (int_of_num 1))
                                                              (int_of_num 1))
                                                         (int_of_num 1))
                                          ==> ((!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) \/
                                               (!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)) /\
                                              convex hull s INTER
                                              {x | a' dot x = b'} =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [192]
                                          proof
                                            assume ~({x | a dot x = b} SUBSET
                                                     {v' | a' dot v' =
                                                           b'}) [193];
                                            ~({x | a dot x = b} INTER
                                              {v' | a' dot v' = b'} =
                                              {})
                                            ==> {x | a dot x = b} INTER
                                                {x | a' dot x = b'} SUBSET
                                                {v' | n dot v' = d}
                                            ==> ~(({x | a dot x = b} INTER
                                                   {x | a' dot x = b'}) INTER
                                                  {v' | n dot v' = d} =
                                                  {})
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [194]
                                            proof
                                              assume ~({x | a dot x = b} INTER
                                                       {v' | a' dot v' =
                                                             b'} =
                                                       {}) [195];
                                              assume {x | a dot x = b} INTER
                                                     {x | a' dot x = b'} SUBSET
                                                     {v' | n dot v' = d} [196];
                                              assume ~(({x | a dot x =
                                                             b} INTER
                                                        {x | a' dot x =
                                                             b'}) INTER
                                                       {v' | n dot v' =
                                                             d} =
                                                       {}) [197];
                                              real_add b
                                              ((n cross vector_sub y x) dot
                                               n) =
                                              b [198]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              real_add b (a dot n) = b [199]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "a"),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,198;
                                              x IN convex hull t
                                              ==> a' dot x = b' [200]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              a' dot x = b' [201]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x:real^3) IN convex hull t") MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,53,200;
                                              s SUBSET
                                              {x | n dot x = d} [202]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              s SUBSET
                                              {x | n dot x = d} /\
                                              affine {x | n dot x = d} [203]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFFINE_HYPERPLANE]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,202;
                                              affine hull s SUBSET
                                              {x | n dot x = d} [204]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,203;
                                              (!x.
                                                   x IN affine hull s
                                                   ==> n dot x = d)
                                              ==> n dot vector_add x a' =
                                                  d /\
                                                  n dot x = d [205]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HULL_INC]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              affine hull s SUBSET
                                              {x | n dot x = d}
                                              ==> n dot vector_add x a' =
                                                  d /\
                                                  n dot x = d [206]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,205;
                                              n dot vector_add x a' = d /\
                                              n dot x = d [207]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "affine hull s SUBSET {x:real^3 | n dot x = d}")
  MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,204,206;
                                              n dot vector_add x a' =
                                              n dot x [208]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x:real = d /\\ y = d ==> x = y"))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,207;
                                              real_add (n dot x)
                                              (a' dot n) =
                                              n dot x
                                              ==> real_add b'
                                                  (a' dot n) =
                                                  b' [209]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              real_add (n dot x)
                                              (n dot a') =
                                              n dot x
                                              ==> real_add b'
                                                  (a' dot n) =
                                                  b' [210]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DOT_SYM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,209;
                                              n dot vector_add x a' =
                                              n dot x
                                              ==> real_add b'
                                                  (a' dot n) =
                                                  b' [211]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DOT_RADD]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,210;
                                              real_add b' (a' dot n) =
                                              b' [212]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(n:real^3) dot (x + a') = n dot x") MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,208,211;
                                              real_add (a' dot x)
                                              (a' dot n) =
                                              b' [213]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a' dot (x:real^3) = b'") SUBST1_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,201,212;
                                              ~(real_add d (n dot n) =
                                                d) [214]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL_0; DOT_EQ_0]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195;
                                              real_add b (a dot n) = b /\
                                              real_add (a' dot x)
                                              (a' dot n) =
                                              b' /\
                                              ~(real_add d (n dot n) =
                                                d) [215]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,199,213,214;
                                              vector_add x n IN
                                              {x | a dot x = b} /\
                                              vector_add x n IN
                                              {x | a' dot x = b'} /\
                                              ~(vector_add x n IN
                                                {v' | n dot v' = d}) [216]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; DOT_RADD]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,215;
                                              (vector_add x n IN
                                               {x | a dot x = b} /\
                                               vector_add x n IN
                                               {x | a' dot x = b'}
                                               ==> vector_add x n IN
                                                   {v' | n dot v' = d})
                                              ==> ((!w.
                                                        w IN s
                                                        ==> real_le
                                                            (a dot w)
                                                            b) \/
                                                   (!w.
                                                        w IN s
                                                        ==> real_ge
                                                            (a dot w)
                                                            b)) /\
                                                  convex hull s INTER
                                                  {x | a' dot x = b'} =
                                                  convex hull
                                                  (s INTER
                                                   {x | a dot x = b}) [217]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ q /\\ ~r ==> (p /\\ q ==> r) ==> s"))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,216;
                                              (!x.
                                                   x IN
                                                   {x | a dot x = b} /\
                                                   x IN
                                                   {x | a' dot x = b'}
                                                   ==> x IN
                                                       {v' | n dot v' =
                                                             d})
                                              ==> ((!w.
                                                        w IN s
                                                        ==> real_le
                                                            (a dot w)
                                                            b) \/
                                                   (!w.
                                                        w IN s
                                                        ==> real_ge
                                                            (a dot w)
                                                            b)) /\
                                                  convex hull s INTER
                                                  {x | a' dot x = b'} =
                                                  convex hull
                                                  (s INTER
                                                   {x | a dot x = b}) [218]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x + n:real^3")))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,195,217;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (SET_RULE
           (parse_term
              "s INTER t SUBSET u ==> !x. x IN s /\\ x IN t ==> x IN u"))))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,197,196,195,218;
                                            int_le (int_of_num 1)
                                            (if ({x | a dot x = b} INTER
                                                 {x | a' dot x = b'}) INTER
                                                {v' | n dot v' = d} =
                                                {}
                                             then int_neg
                                                  (int_of_num 1)
                                             else if {x | a dot x = b} INTER
                                                     {x | a' dot x = b'} SUBSET
                                                     {v' | n dot v' = d}
                                                  then if {x | 
                                                          a dot x =
                                                          b} INTER
                                                          {v' | 
                                                          a' dot v' =
                                                          b'} =
                                                          {}
                                                       then int_neg
                                                            (int_of_num 1)
                                                       else int_sub
                                                            (int_sub
                                                             (int_of_num 3)
                                                            (int_of_num 1))
                                                            (int_of_num 1)
                                                  else int_sub
                                                       (if {x | 
                                                           a dot x =
                                                           b} INTER
                                                           {v' | 
                                                           a' dot v' =
                                                           b'} =
                                                           {}
                                                        then int_neg
                                                             (int_of_num 1)
                                                        else int_sub
                                                             (int_sub
                                                              (int_of_num 3)
                                                             (int_of_num 1))
                                                             (int_of_num 1))
                                                       (int_of_num 1))
                                            ==> ((!w.
                                                      w IN s
                                                      ==> real_le
                                                          (a dot w)
                                                          b) \/
                                                 (!w.
                                                      w IN s
                                                      ==> real_ge
                                                          (a dot w)
                                                          b)) /\
                                                convex hull s INTER
                                                {x | a' dot x = b'} =
                                                convex hull
                                                (s INTER
                                                 {x | a dot x = b}) [219]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (CONV_TAC INT_REDUCE_CONV))),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,194;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,193,219;
                                          int_le (int_of_num 1)
                                          (if ({x | a dot x = b} INTER
                                               {x | a' dot x = b'}) INTER
                                              {v' | n dot v' = d} =
                                              {}
                                           then int_neg (int_of_num 1)
                                           else if {x | a dot x = b} INTER
                                                   {x | a' dot x = b'} SUBSET
                                                   {v' | n dot v' = d}
                                                then if {x | a dot x =
                                                             b} INTER
                                                        {v' | a' dot v' =
                                                              b'} =
                                                        {}
                                                     then int_neg
                                                          (int_of_num 1)
                                                     else if {x | 
                                                             a dot x =
                                                             b} SUBSET
                                                             {v' | 
                                                             a' dot v' =
                                                             b'}
                                                          then 
                                                         int_sub
                                                         (int_of_num 3)
                                                         (int_of_num 1)
                                                          else 
                                                         int_sub
                                                         (int_sub
                                                          (int_of_num 3)
                                                         (int_of_num 1))
                                                         (int_of_num 1)
                                                else int_sub
                                                     (if {x | a dot x =
                                                              b} INTER
                                                         {v' | 
                                                         a' dot v' =
                                                         b'} =
                                                         {}
                                                      then int_neg
                                                           (int_of_num 1)
                                                      else if {x | 
                                                              a dot x =
                                                              b} SUBSET
                                                              {v' | 
                                                              a' dot v' =
                                                              b'}
                                                           then 
                                                          int_sub
                                                          (int_of_num 3)
                                                          (int_of_num 1)
                                                           else 
                                                          int_sub
                                                          (int_sub
                                                           (int_of_num 3)
                                                          (int_of_num 1))
                                                          (int_of_num 1))
                                                     (int_of_num 1))
                                          ==> ((!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) \/
                                               (!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)) /\
                                              convex hull s INTER
                                              {x | a' dot x = b'} =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [220]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "{x:real^3 | a dot x = b} SUBSET {v | a' dot v = b'}")),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,134,192;
                                          int_le (aff_dim t)
                                          (aff_dim
                                          (({x | a dot x = b} INTER
                                            {x | a' dot x = b'}) INTER
                                           {x | n dot x = d}))
                                          ==> ((!w.
                                                    w IN s
                                                    ==> real_le
                                                        (a dot w)
                                                        b) \/
                                               (!w.
                                                    w IN s
                                                    ==> real_ge
                                                        (a dot w)
                                                        b)) /\
                                              convex hull t =
                                              convex hull
                                              (s INTER
                                               {x | a dot x = b}) [221]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [AFF_DIM_AFFINE_INTER_HYPERPLANE;
  AFF_DIM_HYPERPLANE;
  AFFINE_HYPERPLANE;
  DIMINDEX_3;
  AFFINE_INTER]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,220;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "aff_dim(t:real^3->bool)\n      <= aff_dim(({x:real^3 | a dot x = b} INTER {x:real^3 | a' dot x = b'})\n                 INTER {x | n dot x = d})")
  MP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,123,133,221;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFFINE_HULL_CONVEX_HULL])),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,121,120,119,118,122;
                                      convex hull s SUBSET
                                      {x | real_le (a' dot x) b'} /\
                                      convex hull t =
                                      convex hull s INTER
                                      {x | a' dot x = b'} /\
                                      ~(a' = vec 0) /\
                                      (!w.
                                           w IN
                                           affine hull (convex hull s)
                                           ==> vector_add w a' IN
                                               affine hull
                                               (convex hull s))
                                      ==> ((!w.
                                                w IN s
                                                ==> real_le (a dot w) b) \/
                                           (!w.
                                                w IN s
                                                ==> real_ge (a dot w) b)) /\
                                          convex hull t =
                                          convex hull
                                          (s INTER {x | a dot x = b}) [222]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,117;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,116,222;
                                    convex hull s SUBSET
                                    {x | real_le (a' dot x) b'} /\
                                    convex hull t =
                                    convex hull s INTER
                                    {x | a' dot x = b'} /\
                                    (~(convex hull t = convex hull s)
                                     ==> ~(a' = vec 0)) /\
                                    (!w.
                                         w IN
                                         affine hull (convex hull s) /\
                                         ~(convex hull t =
                                           convex hull s)
                                         ==> vector_add w a' IN
                                             affine hull
                                             (convex hull s))
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [223]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "convex hull t:real^3->bool = convex hull s")),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,58,115;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,57,223;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(convex hull t:real^3->bool = {})") ASSUME_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,55,56;
                                !a' b'.
                                    convex hull s SUBSET
                                    {x | real_le (a' dot x) b'} /\
                                    convex hull t =
                                    convex hull s INTER
                                    {x | a' dot x = b'} /\
                                    (~(convex hull t = {}) /\
                                     ~(convex hull t = convex hull s)
                                     ==> ~(a' = vec 0)) /\
                                    (!w.
                                         w IN
                                         affine hull (convex hull s) /\
                                         ~(convex hull t =
                                           convex hull s)
                                         ==> vector_add w a' IN
                                             affine hull
                                             (convex hull s))
                                    ==> ((!w.
                                              w IN s
                                              ==> real_le (a dot w) b) \/
                                         (!w.
                                              w IN s
                                              ==> real_ge (a dot w) b)) /\
                                        convex hull t =
                                        convex hull
                                        (s INTER {x | a dot x = b}) [224]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a':real^3"; parse_term "b':real"]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,51;
                                (?a b.
                                     convex hull s SUBSET
                                     {x | real_le (a dot x) b} /\
                                     convex hull t =
                                     convex hull s INTER
                                     {x | a dot x = b} /\
                                     (~(convex hull t = {}) /\
                                      ~(convex hull t = convex hull s)
                                      ==> ~(a = vec 0)) /\
                                     (!w.
                                          w IN
                                          affine hull (convex hull s) /\
                                          ~(convex hull t =
                                            convex hull s)
                                          ==> vector_add w a IN
                                              affine hull
                                              (convex hull s)))
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [225]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,224;
                                (polyhedron (convex hull s)
                                 ==> (convex hull t exposed_face_of
                                      convex hull s) =
                                     (convex hull t face_of
                                      convex hull s))
                                ==> ((!w.
                                          w IN s
                                          ==> real_le (a dot w) b) \/
                                     (!w.
                                          w IN s
                                          ==> real_ge (a dot w) b)) /\
                                    convex hull t =
                                    convex hull
                                    (s INTER {x | a dot x = b}) [226]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [POLYHEDRON_CONVEX_HULL; EXPOSED_FACE_OF_PARALLEL]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,225;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "convex hull s:real^3->bool";
     parse_term "convex hull t:real^3->bool"] EXPOSED_FACE_OF_POLYHEDRON)),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,50,226;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:real^3) dot y = b") ASSUME_TAC),4,7,6,18,21,20,37,36,35,34,41,40,44,43,46,48,49;
                            (n dot vector_sub y x = (real_of_num 0) /\
                             n cross vector_sub y x = vec 0) =
                            (n = vec 0 \/ vector_sub y x = vec 0)
                            ==> ~(a = vec 0) /\
                                ((!w. w IN s ==> real_le (a dot w) b) \/
                                 (!w. w IN s ==> real_ge (a dot w) b)) /\
                                convex hull t =
                                convex hull (s INTER {x | a dot x = b}) [227]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DOT_RSUB; VECTOR_SUB_EQ; REAL_SUB_0]),4,7,6,18,21,20,37,36,35,34,41,40,44,43,45;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "n:real^3"; parse_term "y - x:real^3"]
     NORM_AND_CROSS_EQ_0)),4,7,6,18,21,20,37,36,35,34,41,40,44,43,227;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),4,7,6,18,21,20,37,36,35,34,41,40,42;
                        let a = n cross vector_sub y x in
                        ~(a = vec 0) /\
                        (let b = a dot x in
                         ((!w. w IN s ==> real_le (a dot w) b) \/
                          (!w. w IN s ==> real_ge (a dot w) b)) /\
                         convex hull t =
                         convex hull (s INTER {x | a dot x = b})) [228]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x:real^3) IN s /\\ y IN s") STRIP_ASSUME_TAC),4,7,6,18,21,20,37,36,35,34,38,39;
                        x IN s /\
                        y IN s /\
                        (let a = n cross vector_sub y x in
                         ~(a = vec 0) /\
                         (let b = a dot x in
                          ((!w. w IN s ==> real_le (a dot w) b) \/
                           (!w. w IN s ==> real_ge (a dot w) b)) /\
                          convex hull t =
                          convex hull (s INTER {x | a dot x = b}))) [229]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 2 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])),4,7,6,18,21,20,37,36,35,34,228;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:real^3"; parse_term "y:real^3"]),4,7,6,18,21,20,37,36,35,34,229;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),4,7,6,18,21,20,25,24,23,33;
                    !a a'.
                        ~(a = a') /\ u = {a, a'}
                        ==> (?x y.
                                 x IN s /\
                                 y IN s /\
                                 (let a = n cross vector_sub y x in
                                  ~(a = vec 0) /\
                                  (let b = a dot x in
                                   ((!w.
                                         w IN s ==> real_le (a dot w) b) \/
                                    (!w.
                                         w IN s ==> real_ge (a dot w) b)) /\
                                   convex hull t =
                                   convex hull
                                   (s INTER {x | a dot x = b})))) [230]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:real^3"; parse_term "y:real^3"]),4,7,6,18,21,20,25,24,23,32;
                    (?a a'. ~(a = a') /\ u = {a, a'})
                    ==> (?x y.
                             x IN s /\
                             y IN s /\
                             (let a = n cross vector_sub y x in
                              ~(a = vec 0) /\
                              (let b = a dot x in
                               ((!w. w IN s ==> real_le (a dot w) b) \/
                                (!w. w IN s ==> real_ge (a dot w) b)) /\
                               convex hull t =
                               convex hull (s INTER {x | a dot x = b})))) [231]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),4,7,6,18,21,20,25,24,23,230;
                    u HAS_SIZE 2
                    ==> (?x y.
                             x IN s /\
                             y IN s /\
                             (let a = n cross vector_sub y x in
                              ~(a = vec 0) /\
                              (let b = a dot x in
                               ((!w. w IN s ==> real_le (a dot w) b) \/
                                (!w. w IN s ==> real_ge (a dot w) b)) /\
                               convex hull t =
                               convex hull (s INTER {x | a dot x = b})))) [232]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),4,7,6,18,21,20,25,24,23,231;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(u:real^3->bool) HAS_SIZE 2") MP_TAC),4,7,6,18,21,20,25,24,23,31,232;
                  (?b.
                       ~affine_dependent b /\
                       b SUBSET t /\
                       affine hull b = affine hull t)
                  ==> (?x y.
                           x IN s /\
                           y IN s /\
                           (let a = n cross vector_sub y x in
                            ~(a = vec 0) /\
                            (let b = a dot x in
                             ((!w. w IN s ==> real_le (a dot w) b) \/
                              (!w. w IN s ==> real_ge (a dot w) b)) /\
                             convex hull t =
                             convex hull (s INTER {x | a dot x = b})))) [233]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real^3->bool") STRIP_ASSUME_TAC)),4,7,6,18,21,20,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "t:real^3->bool") AFFINE_BASIS_EXISTS)),4,7,6,18,21,20,233;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFF_DIM_CONVEX_HULL])),4,7,6,18,17,16,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),4,7,6,11,10,15;
            (?t. t SUBSET s /\ f = convex hull t)
            ==> (?x y.
                     x IN s /\
                     y IN s /\
                     (let a = n cross vector_sub y x in
                      ~(a = vec 0) /\
                      (let b = a dot x in
                       ((!w. w IN s ==> real_le (a dot w) b) \/
                        (!w. w IN s ==> real_ge (a dot w) b)) /\
                       f = convex hull (s INTER {x | a dot x = b})))) [234]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real^3->bool") MP_TAC)),4,7,6,11,10,14;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?t:real^3->bool. t SUBSET s /\\ f = convex hull t")
  MP_TAC),4,7,6,11,10,13,234;
          f face_of convex hull s /\ aff_dim f = (int_of_num 1)
          ==> (?x y.
                   x IN s /\
                   y IN s /\
                   (let a = n cross vector_sub y x in
                    ~(a = vec 0) /\
                    (let b = a dot x in
                     ((!w. w IN s ==> real_le (a dot w) b) \/
                      (!w. w IN s ==> real_ge (a dot w) b)) /\
                     f = convex hull (s INTER {x | a dot x = b})))) [235]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,7,6,9;
          !y x.
              x IN s /\
              y IN s /\
              (let a = n cross vector_sub y x in
               ~(a = vec 0) /\
               (let b = a dot x in
                ((!w. w IN s ==> real_le (a dot w) b) \/
                 (!w. w IN s ==> real_ge (a dot w) b)) /\
                f = convex hull (s INTER {x | a dot x = b})))
              ==> f face_of convex hull s /\ aff_dim f = (int_of_num 1) [236]
          proof
            let y x be real^3;
            !a b.
                a dot x = b
                ==> n cross vector_sub y x = a
                ==> x IN s /\
                    y IN s /\
                    ~(a = vec 0) /\
                    ((!w. w IN s ==> real_le (a dot w) b) \/
                     (!w. w IN s ==> real_ge (a dot w) b)) /\
                    f = convex hull (s INTER {x | a dot x = b})
                ==> f face_of convex hull s /\
                    aff_dim f = (int_of_num 1) [237]
            proof
              let a be real^3;
              let b be real;
              assume a dot x = b [238];
              assume n cross vector_sub y x = a [239];
              f = convex hull (s INTER {x | a dot x = b})
              ==> (!w. w IN s ==> real_le (a dot w) b) \/
                  (!w. w IN s ==> real_ge (a dot w) b)
              ==> ~(a = vec 0)
              ==> y IN s
              ==> x IN s
              ==> f face_of convex hull s /\ aff_dim f = (int_of_num 1) [240]
              proof
                assume f = convex hull (s INTER {x | a dot x = b}) [241];
                assume (!w. w IN s ==> real_le (a dot w) b) \/
                       (!w. w IN s ==> real_ge (a dot w) b) [242];
                assume ~(a = vec 0) [243];
                assume y IN s [244];
                assume x IN s [245];
                convex hull {x | a dot x = b} = {x | a dot x = b} [246]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONVEX_HULL_EQ; CONVEX_HYPERPLANE]),4,7,6,239,238,245,244,243,242,241;
                convex hull {x | a dot x = b} SUBSET {x | a dot x = b} [247]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s = t ==> s SUBSET t"))),4,7,6,239,238,245,244,243,242,241,246;
                convex hull (s INTER {x | a dot x = b}) SUBSET
                convex hull {x | a dot x = b} /\
                convex hull {x | a dot x = b} SUBSET {x | a dot x = b} [248]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HULL_MONO; INTER_SUBSET]),4,7,6,239,238,245,244,243,242,241,247;
                ?t.
                    convex hull (s INTER {x | a dot x = b}) SUBSET t /\
                    t SUBSET {x | a dot x = b} [249]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "convex hull {x:real^3 | a dot x = b}")),4,7,6,239,238,245,244,243,242,241,248;
                convex hull (s INTER {x | a dot x = b}) SUBSET
                {x | a dot x = b} [250]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,7,6,239,238,245,244,243,242,241,249;
                convex hull (s INTER {x | a dot x = b}) SUBSET
                convex hull s INTER {x | a dot x = b} [251]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTER; HULL_MONO; INTER_SUBSET]),4,7,6,239,238,245,244,243,242,241,250;
                s SUBSET {x | a dot x = b}
                ==> convex hull s INTER {x | a dot x = b} SUBSET
                    convex hull (s INTER {x | a dot x = b}) [252]
                proof
                  assume s SUBSET {x | a dot x = b} [253];
                  convex hull s INTER {x | a dot x = b} SUBSET
                  convex hull s [254]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,7,6,239,238,245,244,243,242,241,253;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "s SUBSET t ==> s INTER t = s")]),4,7,6,239,238,245,244,243,242,241,253,254;
                ~(s SUBSET {x | a dot x = b})
                ==> convex hull s INTER {x | a dot x = b} SUBSET
                    convex hull (s INTER {x | a dot x = b}) [255]
                proof
                  assume ~(s SUBSET {x | a dot x = b}) [256];
                  s INTER {x | a dot x = b} SUBSET
                  convex hull (s INTER {x | a dot x = b}) /\
                  s DIFF {x | a dot x = b} SUBSET
                  convex hull (s DIFF {x | a dot x = b}) [257]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [HULL_SUBSET]),4,7,6,239,238,245,244,243,242,241,256;
                  s SUBSET
                  convex hull (s INTER {x | a dot x = b}) UNION
                  convex hull (s DIFF {x | a dot x = b}) [258]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s INTER t SUBSET (P hull (s INTER t)) /\\\n          s DIFF t SUBSET (P hull (s DIFF t))\n          ==> s SUBSET (P hull (s INTER t)) UNION (P hull (s DIFF t))"))),4,7,6,239,238,245,244,243,242,241,256,257;
                  convex hull s SUBSET
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) [259]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MONO),4,7,6,239,238,245,244,243,242,241,256,258;
                  convex hull s INTER {x | a dot x = b} SUBSET
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) INTER
                  {x | a dot x = b} [260]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> (s INTER u) SUBSET (t INTER u)"))),4,7,6,239,238,245,244,243,242,241,256,259;
                  ~(s INTER {x | a dot x = b} = {}) /\
                  ~(s DIFF {x | a dot x = b} = {}) [261]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,239,238,245,244,243,242,241,256;
                  convex (convex hull (s INTER {x | a dot x = b})) /\
                  ~(convex hull (s INTER {x | a dot x = b}) = {}) /\
                  convex (convex hull (s DIFF {x | a dot x = b})) /\
                  ~(convex hull (s DIFF {x | a dot x = b}) = {}) [262]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CONVEX_CONVEX_HULL; CONVEX_HULL_EQ_EMPTY]),4,7,6,239,238,245,244,243,242,241,256,261;
                  !p q u.
                      p IN convex hull (s INTER {x | a dot x = b})
                      ==> q IN convex hull (s DIFF {x | a dot x = b})
                      ==> real_le (real_of_num 0) u
                      ==> real_le u (real_of_num 1)
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          {x | a dot x = b}
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          convex hull (s INTER {x | a dot x = b}) [263]
                  proof
                    let p q be real^3;
                    let u be real;
                    real_le u (real_of_num 1)
                    ==> real_le (real_of_num 0) u
                    ==> q IN convex hull (s DIFF {x | a dot x = b})
                    ==> p IN convex hull (s INTER {x | a dot x = b})
                    ==> vector_add (real_sub (real_of_num 1) u % p)
                        (u % q) IN
                        {x | a dot x = b}
                    ==> vector_add (real_sub (real_of_num 1) u % p)
                        (u % q) IN
                        convex hull (s INTER {x | a dot x = b}) [264]
                    proof
                      assume real_le u (real_of_num 1) [265];
                      assume real_le (real_of_num 0) u [266];
                      assume q IN
                             convex hull (s DIFF {x | a dot x = b}) [267];
                      assume p IN
                             convex hull (s INTER {x | a dot x = b}) [268];
                      u = (real_of_num 0)
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          {x | a dot x = b}
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          convex hull (s INTER {x | a dot x = b}) [269]
                      proof
                        assume u = (real_of_num 0) [270];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "(&1 - &0) % p + &0 % q:real^N = p")]),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,270;
                      ~(u = (real_of_num 0))
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          {x | a dot x = b}
                      ==> vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          convex hull (s INTER {x | a dot x = b}) [271]
                      proof
                        assume ~(u = (real_of_num 0)) [272];
                        (!w. w IN s ==> real_le (a dot w) b)
                        ==> ~(real_add
                              (real_mul (real_sub (real_of_num 1) u)
                              (a dot p))
                              (real_mul u (a dot q)) =
                              b) [273]
                        proof
                          assume !w. w IN s ==> real_le (a dot w) b [274];
                          s INTER {x | a dot x = b} SUBSET
                          {x | a dot x = b} [275]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,7,6,239,238,245,244,243,241,256,267,266,265,272,274;
                          s INTER {x | a dot x = b} SUBSET
                          {x | a dot x = b} /\
                          convex {x | a dot x = b} [276]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HYPERPLANE]),4,7,6,239,238,245,244,243,241,256,267,266,265,272,274,275;
                          convex hull (s INTER {x | a dot x = b}) SUBSET
                          {x | a dot x = b} [277]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,256,267,266,265,272,274,276;
                          p IN {x | a dot x = b} [278]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,277;
                          p IN {x | a dot x = b}
                          ==> real_mul (real_sub (real_of_num 1) u)
                              (a dot p) =
                              real_mul (real_sub (real_of_num 1) u) b [279]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM]),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274;
                          real_mul (real_sub (real_of_num 1) u)
                          (a dot p) =
                          real_mul (real_sub (real_of_num 1) u) b [280]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p IN {x:real^3 | a dot x = b}") MP_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,278,279;
                          real_lt (real_of_num 0) u [281]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274;
                          s DIFF {x | a dot x = b} SUBSET
                          {x | real_lt (a dot x) b} [282]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_DIFF; IN_ELIM_THM; REAL_LT_LE]),4,7,6,239,238,245,244,243,241,256,268,266,265,272,274;
                          s DIFF {x | a dot x = b} SUBSET
                          {x | real_lt (a dot x) b} /\
                          convex {x | real_lt (a dot x) b} [283]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_LT]),4,7,6,239,238,245,244,243,241,256,268,266,265,272,274,282;
                          convex hull (s DIFF {x | a dot x = b}) SUBSET
                          {x | real_lt (a dot x) b} [284]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,256,268,266,265,272,274,283;
                          q IN {x | real_lt (a dot x) b} [285]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,284;
                          real_lt (a dot q) b [286]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "(a:real^3) dot q < b <=> q IN {x | a dot x < b}")]),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,285;
                          real_lt (real_of_num 0) u /\
                          real_lt (a dot q) b [287]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,281,286;
                          real_lt (real_mul u (a dot q)) (real_mul u b) [288]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,287;
                          real_mul (real_sub (real_of_num 1) u)
                          (a dot p) =
                          real_mul (real_sub (real_of_num 1) u) b /\
                          real_lt (real_mul u (a dot q)) (real_mul u b) [289]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,280,288;
                          real_lt
                          (real_add
                           (real_mul (real_sub (real_of_num 1) u)
                           (a dot p))
                          (real_mul u (a dot q)))
                          b [290]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&1 - u) * p = (&1 - u) * b /\\ u * q < u * b\n          ==> (&1 - u) * p + u * q < b"))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,289;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x < y ==> ~(x = y)"))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,274,290;
                        (!w. w IN s ==> real_ge (a dot w) b)
                        ==> ~(real_add
                              (real_mul (real_sub (real_of_num 1) u)
                              (a dot p))
                              (real_mul u (a dot q)) =
                              b) [291]
                        proof
                          assume !w. w IN s ==> real_ge (a dot w) b [292];
                          s INTER {x | a dot x = b} SUBSET
                          {x | a dot x = b} [293]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,7,6,239,238,245,244,243,241,256,267,266,265,272,292;
                          s INTER {x | a dot x = b} SUBSET
                          {x | a dot x = b} /\
                          convex {x | a dot x = b} [294]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HYPERPLANE]),4,7,6,239,238,245,244,243,241,256,267,266,265,272,292,293;
                          convex hull (s INTER {x | a dot x = b}) SUBSET
                          {x | a dot x = b} [295]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,256,267,266,265,272,292,294;
                          p IN {x | a dot x = b} [296]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,295;
                          p IN {x | a dot x = b}
                          ==> real_mul (real_sub (real_of_num 1) u)
                              (a dot p) =
                              real_mul (real_sub (real_of_num 1) u) b [297]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM]),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292;
                          real_mul (real_sub (real_of_num 1) u)
                          (a dot p) =
                          real_mul (real_sub (real_of_num 1) u) b [298]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p IN {x:real^3 | a dot x = b}") MP_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,296,297;
                          real_lt (real_of_num 0) u [299]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292;
                          (!w. w IN s ==> real_le b (a dot w))
                          ==> s DIFF {x | a dot x = b} SUBSET
                              {x | real_gt (a dot x) b} [300]
                          proof
                            assume !w. w IN s ==> real_le b (a dot w) [301];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_DIFF; IN_ELIM_THM; real_gt; REAL_LT_LE]),4,7,6,239,238,245,244,243,241,256,268,266,265,272,301;
                          s DIFF {x | a dot x = b} SUBSET
                          {x | real_gt (a dot x) b} [302]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [real_ge])),4,7,6,239,238,245,244,243,241,256,268,266,265,272,292,300;
                          s DIFF {x | a dot x = b} SUBSET
                          {x | real_gt (a dot x) b} /\
                          convex {x | real_gt (a dot x) b} [303]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_GT]),4,7,6,239,238,245,244,243,241,256,268,266,265,272,292,302;
                          convex hull (s DIFF {x | a dot x = b}) SUBSET
                          {x | real_gt (a dot x) b} [304]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,256,268,266,265,272,292,303;
                          q IN {x | real_gt (a dot x) b} [305]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,304;
                          real_gt (a dot q) b [306]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "(a:real^3) dot q > b <=> q IN {x | a dot x > b}")]),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,305;
                          real_lt b (a dot q) [307]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_gt]),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,306;
                          real_lt (real_of_num 0) u /\
                          real_lt b (a dot q) [308]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,299,307;
                          real_lt (real_mul u b) (real_mul u (a dot q)) [309]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,308;
                          real_mul (real_sub (real_of_num 1) u)
                          (a dot p) =
                          real_mul (real_sub (real_of_num 1) u) b /\
                          real_lt (real_mul u b) (real_mul u (a dot q)) [310]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,298,309;
                          real_gt
                          (real_add
                           (real_mul (real_sub (real_of_num 1) u)
                           (a dot p))
                          (real_mul u (a dot q)))
                          b [311]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&1 - u) * p = (&1 - u) * b /\\ u * b < u * q\n          ==> (&1 - u) * p + u * q > b"))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,310;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x > y ==> ~(x = y)"))),4,7,6,239,238,245,244,243,241,256,268,267,266,265,272,292,311;
                        ~(real_add
                          (real_mul (real_sub (real_of_num 1) u)
                          (a dot p))
                          (real_mul u (a dot q)) =
                          b) [312]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,272,273,291;
                        ~(a dot
                          vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) =
                          b) [313]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DOT_RADD; DOT_RMUL]),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,272,312;
                        ~(vector_add (real_sub (real_of_num 1) u % p)
                          (u % q) IN
                          {x | a dot x = b}) [314]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,272,313;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,272,314;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = &0")),4,7,6,239,238,245,244,243,242,241,256,268,267,266,265,269,271;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 DISCH_TAC),4,7,6,239,238,245,244,243,242,241,256,264;
                  !x u y.
                      x IN convex hull (s INTER {x | a dot x = b})
                      ==> y IN convex hull (s DIFF {x | a dot x = b})
                      ==> real_le (real_of_num 0) u
                      ==> real_le u (real_of_num 1)
                      ==> vector_add (real_sub (real_of_num 1) u % x)
                          (u % y) IN
                          {x | a dot x = b}
                      ==> vector_add (real_sub (real_of_num 1) u % x)
                          (u % y) IN
                          convex hull (s INTER {x | a dot x = b}) [315]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:real^3"; parse_term "u:real"; parse_term "q:real^3"]),4,7,6,239,238,245,244,243,242,241,256,263;
                  {vector_add (real_sub (real_of_num 1) u % x) (u % y) | 
                  x IN convex hull (s INTER {x | a dot x = b}) /\
                  y IN convex hull (s DIFF {x | a dot x = b}) /\
                  real_le (real_of_num 0) u /\
                  real_le u (real_of_num 1)} INTER
                  {x | a dot x = b} SUBSET
                  convex hull (s INTER {x | a dot x = b}) [316]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INTER; IMP_CONJ; FORALL_IN_GSPEC]),4,7,6,239,238,245,244,243,242,241,256,315;
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) =
                  {vector_add (real_sub (real_of_num 1) u % x) (u % y) | 
                  x IN convex hull (s INTER {x | a dot x = b}) /\
                  y IN convex hull (s DIFF {x | a dot x = b}) /\
                  real_le (real_of_num 0) u /\
                  real_le u (real_of_num 1)}
                  ==> convex hull
                      (convex hull (s INTER {x | a dot x = b}) UNION
                       convex hull (s DIFF {x | a dot x = b})) INTER
                      {x | a dot x = b} SUBSET
                      convex hull (s INTER {x | a dot x = b}) [317]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,7,6,239,238,245,244,243,242,241,256,316;
                  (convex (convex hull (s INTER {x | a dot x = b})) /\
                   ~(convex hull (s INTER {x | a dot x = b}) = {}) /\
                   convex (convex hull (s DIFF {x | a dot x = b})) /\
                   ~(convex hull (s DIFF {x | a dot x = b}) = {})
                   ==> convex hull
                       (convex hull (s INTER {x | a dot x = b}) UNION
                        convex hull (s DIFF {x | a dot x = b})) =
                       {vector_add (real_sub (real_of_num 1) u % x)
                        (u % y) | x IN
                                  convex hull
                                  (s INTER {x | a dot x = b}) /\
                                  y IN
                                  convex hull
                                  (s DIFF {x | a dot x = b}) /\
                                  real_le (real_of_num 0) u /\
                                  real_le u (real_of_num 1)})
                  ==> convex hull
                      (convex hull (s INTER {x | a dot x = b}) UNION
                       convex hull (s DIFF {x | a dot x = b})) INTER
                      {x | a dot x = b} SUBSET
                      convex hull (s INTER {x | a dot x = b}) [318]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,7,6,239,238,245,244,243,242,241,256,262,317;
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) INTER
                  {x | a dot x = b} SUBSET
                  convex hull (s INTER {x | a dot x = b}) [319] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o)
        ((o)
           ((o) MP_TAC
              (PART_MATCH ((o) lhs rand) CONVEX_HULL_UNION_NONEMPTY_EXPLICIT))
           lhand) lhand) snd)),4,7,6,239,238,245,244,243,242,241,256,318;
                  convex hull s INTER {x | a dot x = b} SUBSET
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) INTER
                  {x | a dot x = b} /\
                  convex hull
                  (convex hull (s INTER {x | a dot x = b}) UNION
                   convex hull (s DIFF {x | a dot x = b})) INTER
                  {x | a dot x = b} SUBSET
                  convex hull (s INTER {x | a dot x = b}) [320]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,256,260,319;
                  ?t.
                      convex hull s INTER {x | a dot x = b} SUBSET t /\
                      t SUBSET convex hull (s INTER {x | a dot x = b}) [321]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "convex hull (convex hull (s INTER {x:real^3 | a dot x = b}) UNION\n                     convex hull (s DIFF {x | a dot x = b})) INTER\n        {x | a dot x = b}")),4,7,6,239,238,245,244,243,242,241,256,320;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,7,6,239,238,245,244,243,242,241,256,321;
                convex hull s INTER {x | a dot x = b} SUBSET
                convex hull (s INTER {x | a dot x = b}) [322]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s SUBSET {x:real^3 | a dot x = b}")),4,7,6,239,238,245,244,243,242,241,252,255;
                convex hull (s INTER {x | a dot x = b}) SUBSET
                convex hull s INTER {x | a dot x = b} /\
                convex hull s INTER {x | a dot x = b} SUBSET
                convex hull (s INTER {x | a dot x = b}) [323]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,251,322;
                convex hull (s INTER {x | a dot x = b}) =
                convex hull s INTER {x | a dot x = b} [324]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,7,6,239,238,245,244,243,242,241,323;
                (!w. w IN s ==> real_le (a dot w) b)
                ==> convex hull s INTER {x | a dot x = b} face_of
                    convex hull s [325]
                proof
                  assume !w. w IN s ==> real_le (a dot w) b [326];
                  s SUBSET {x | real_le (a dot x) b} [327]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),4,7,6,239,238,245,244,243,241,326;
                  s SUBSET {x | real_le (a dot x) b} /\
                  convex {x | real_le (a dot x) b} [328]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_LE]),4,7,6,239,238,245,244,243,241,326,327;
                  convex hull s SUBSET {x | real_le (a dot x) b} [329]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,326,328;
                  !x. x IN convex hull s ==> real_le (a dot x) b [330]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [SET_RULE (parse_term "(!x. x IN s ==> P x) <=> s SUBSET {x | P x}")]),4,7,6,239,238,245,244,243,241,326,329;
                  convex (convex hull s) /\
                  (!x. x IN convex hull s ==> real_le (a dot x) b) [331]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),4,7,6,239,238,245,244,243,241,326,330;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_INTER_SUPPORTING_HYPERPLANE_LE),4,7,6,239,238,245,244,243,241,326,331;
                (!w. w IN s ==> real_ge (a dot w) b)
                ==> convex hull s INTER {x | a dot x = b} face_of
                    convex hull s [332]
                proof
                  assume !w. w IN s ==> real_ge (a dot w) b [333];
                  s SUBSET {x | real_ge (a dot x) b} [334]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),4,7,6,239,238,245,244,243,241,333;
                  s SUBSET {x | real_ge (a dot x) b} /\
                  convex {x | real_ge (a dot x) b} [335]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HALFSPACE_GE]),4,7,6,239,238,245,244,243,241,333,334;
                  convex hull s SUBSET {x | real_ge (a dot x) b} [336]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_MINIMAL),4,7,6,239,238,245,244,243,241,333,335;
                  !x. x IN convex hull s ==> real_ge (a dot x) b [337]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [SET_RULE (parse_term "(!x. x IN s ==> P x) <=> s SUBSET {x | P x}")]),4,7,6,239,238,245,244,243,241,333,336;
                  convex (convex hull s) /\
                  (!x. x IN convex hull s ==> real_ge (a dot x) b) [338]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_CONVEX_HULL]),4,7,6,239,238,245,244,243,241,333,337;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_INTER_SUPPORTING_HYPERPLANE_GE),4,7,6,239,238,245,244,243,241,333,338;
                convex hull s INTER {x | a dot x = b} face_of
                convex hull s [339]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,7,6,239,238,245,244,243,242,241,325,332;
                convex hull (s INTER {x | a dot x = b}) face_of
                convex hull s [340] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "convex hull (s INTER {x:real^3 | a dot x = b}) =\n        (convex hull s) INTER {x | a dot x = b}")
  SUBST1_TAC),4,7,6,239,238,245,244,243,242,241,324,339;
                f face_of convex hull s [341]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,239,238,245,244,243,242,241,340;
                s INTER {x | a dot x = b} SUBSET
                {x | a dot x = b} INTER {x | n dot x = d} [342]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,7,6,239,238,245,244,243,242,241;
                int_le (aff_dim (s INTER {x | a dot x = b}))
                (aff_dim ({x | a dot x = b} INTER {x | n dot x = d})) [343]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),4,7,6,239,238,245,244,243,242,241,342;
                {x | a dot x = b} SUBSET {v' | n dot v' = d}
                ==> ~({x | a dot x = b} INTER {v' | n dot v' = d} = {})
                ==> F [344]
                proof
                  assume {x | a dot x = b} SUBSET {v' | n dot v' = d} [345];
                  assume ~({x | a dot x = b} INTER {v' | n dot v' = d} =
                           {}) [346];
                  (n cross vector_sub y x) dot n = (real_of_num 0) [347]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),4,7,6,239,238,245,244,243,242,241,346;
                  a dot n = (real_of_num 0) [348]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "a"),4,7,6,239,238,245,244,243,242,241,346,347;
                  (vector_add x n IN {x | a dot x = b}
                   ==> vector_add x n IN {v' | n dot v' = d})
                  ==> F [349]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; DOT_RADD; REAL_EQ_ADD_LCANCEL_0; DOT_EQ_0]),4,7,6,239,238,245,244,243,242,241,346,348;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "x + n:real^3")))
     (GEN_REWRITE_RULE I [SUBSET]))),4,7,6,239,238,245,244,243,242,241,346,345,349;
                int_le
                (if {x | a dot x = b} INTER {v' | n dot v' = d} = {}
                 then int_neg (int_of_num 1)
                 else if {x | a dot x = b} SUBSET {v' | n dot v' = d}
                      then int_sub (int_of_num 3) (int_of_num 1)
                      else int_sub
                           (int_sub (int_of_num 3) (int_of_num 1))
                           (int_of_num 1))
                (int_of_num 1) [350]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (CONV_TAC INT_REDUCE_CONV))),4,7,6,239,238,245,244,243,242,241,344;
                int_le
                (aff_dim ({x | a dot x = b} INTER {x | n dot x = d}))
                (int_of_num 1) [351] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [AFF_DIM_AFFINE_INTER_HYPERPLANE;
  AFFINE_HYPERPLANE;
  AFF_DIM_HYPERPLANE;
  DIMINDEX_3]),4,7,6,239,238,245,244,243,242,241,350;
                int_le (aff_dim (s INTER {x | a dot x = b}))
                (aff_dim ({x | a dot x = b} INTER {x | n dot x = d})) /\
                int_le
                (aff_dim ({x | a dot x = b} INTER {x | n dot x = d}))
                (int_of_num 1) [352]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,343,351;
                ?y.
                    int_le (aff_dim (s INTER {x | a dot x = b})) y /\
                    int_le y (int_of_num 1) [353]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "aff_dim({x:real^3 | a dot x = b} INTER {x | n dot x = d})")),4,7,6,239,238,245,244,243,242,241,352;
                int_le (aff_dim (s INTER {x | a dot x = b}))
                (int_of_num 1) [354]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_TRANS),4,7,6,239,238,245,244,243,242,241,353;
                int_le
                (aff_dim (convex hull (s INTER {x | a dot x = b})))
                (int_of_num 1) [355]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFF_DIM_CONVEX_HULL]),4,7,6,239,238,245,244,243,242,241,354;
                int_le (int_of_num 1)
                (if x = y then (int_of_num 0) else (int_of_num 1)) [356]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CROSS_0; VECTOR_SUB_REFL; INT_LE_REFL]),4,7,6,239,238,245,244,243,242,241;
                int_le (int_of_num 1) (aff_dim {x, y}) [357]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [AFF_DIM_2]),4,7,6,239,238,245,244,243,242,241,356;
                x IN s INTER {x | a dot x = b} [358]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INTER; IN_ELIM_THM]),4,7,6,239,238,245,244,243,242,241;
                x IN convex hull (s INTER {x | a dot x = b}) [359]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),4,7,6,239,238,245,244,243,242,241,358;
                a dot x = b
                ==> n cross vector_sub y x = a
                ==> a dot y = b [360]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (VEC3_TAC),4,7,6,245,244,243,242,241;
                a dot y = b [361]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "n cross (y - x) = a"; parse_term "(a:real^3) dot x = b"]),4,7,6,239,238,245,244,243,242,241,360;
                y IN s INTER {x | a dot x = b} [362]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INTER; IN_ELIM_THM]),4,7,6,239,238,245,244,243,242,241,361;
                y IN convex hull (s INTER {x | a dot x = b}) [363]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HULL_INC),4,7,6,239,238,245,244,243,242,241,362;
                x IN convex hull (s INTER {x | a dot x = b}) /\
                y IN convex hull (s INTER {x | a dot x = b}) [364]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,359,363;
                {x, y} SUBSET convex hull (s INTER {x | a dot x = b}) [365]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET]),4,7,6,239,238,245,244,243,242,241,364;
                int_le (aff_dim {x, y})
                (aff_dim (convex hull (s INTER {x | a dot x = b}))) [366]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AFF_DIM_SUBSET),4,7,6,239,238,245,244,243,242,241,365;
                int_le (int_of_num 1) (aff_dim {x, y}) /\
                int_le (aff_dim {x, y})
                (aff_dim (convex hull (s INTER {x | a dot x = b}))) [367]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,357,366;
                ?y.
                    int_le (int_of_num 1) y /\
                    int_le y
                    (aff_dim (convex hull (s INTER {x | a dot x = b}))) [368]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "aff_dim{x:real^3,y}")),4,7,6,239,238,245,244,243,242,241,367;
                int_le (int_of_num 1)
                (aff_dim (convex hull (s INTER {x | a dot x = b}))) [369]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_TRANS),4,7,6,239,238,245,244,243,242,241,368;
                int_le
                (aff_dim (convex hull (s INTER {x | a dot x = b})))
                (int_of_num 1) /\
                int_le (int_of_num 1)
                (aff_dim (convex hull (s INTER {x | a dot x = b}))) [370]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,355,369;
                aff_dim f = (int_of_num 1) [371]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_LE_ANTISYM]),4,7,6,239,238,245,244,243,242,241,370;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,239,238,245,244,243,242,241,341,371;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),4,7,6,239,238,240;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),4,7,6,237;
          !x y.
              x IN s /\
              y IN s /\
              (let a = n cross vector_sub y x in
               ~(a = vec 0) /\
               (let b = a dot x in
                ((!w. w IN s ==> real_le (a dot w) b) \/
                 (!w. w IN s ==> real_ge (a dot w) b)) /\
                f = convex hull (s INTER {x | a dot x = b})))
              ==> f face_of convex hull s /\ aff_dim f = (int_of_num 1) [372]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:real^3"; parse_term "y:real^3"]),4,7,6,236;
          (?x y.
               x IN s /\
               y IN s /\
               (let a = n cross vector_sub y x in
                ~(a = vec 0) /\
                (let b = a dot x in
                 ((!w. w IN s ==> real_le (a dot w) b) \/
                  (!w. w IN s ==> real_ge (a dot w) b)) /\
                 f = convex hull (s INTER {x | a dot x = b}))))
          ==> f face_of convex hull s /\ aff_dim f = (int_of_num 1) [373]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,7,6,372;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,7,6,235,373;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,7,6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Given a coplanar set, return exhaustive edge case theorem.                *)
(* ------------------------------------------------------------------------- *)

let COMPUTE_EDGES_CONV =
  let lemma = Miz3_inline.prove
   (`(x INSERT s) INTER {x | P x} =
                        if P x then x INSERT (s INTER {x | P x})
                        else s INTER {x | P x}`,
    ("@binding:100/platonic.ml:1063:14:__miz3_local_58108:0", {miz|parameter x be ?1290122;
parameter s P be ?1290122->bool;
x INSERT s INTER {x | P x} =
(if P x then x INSERT (s INTER {x | P x}) else s INTER {x | P x})
proof
  cases;
  suppose P x [case_hyp];
    x INSERT s INTER {x | P x} = x INSERT (s INTER {x | P x}) [reduced] by ASM SET_TAC [], case_hyp;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~P x [case_hyp2];
    x INSERT s INTER {x | P x} = s INTER {x | P x} [reduced2] by ASM SET_TAC [], case_hyp2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz})) in
  fun tm ->
    let th1 = MATCH_MP COMPUTE_FACES_1 (COPLANAR_HYPERPLANE_RULE tm) in
    let th2 = MP (CONV_RULE(LAND_CONV
     (COMB2_CONV (RAND_CONV(PURE_REWRITE_CONV[FINITE_INSERT; FINITE_EMPTY]))
                 (RAND_CONV VECTOR3_EQ_0_CONV THENC
                  GEN_REWRITE_CONV I [NOT_CLAUSES]) THENC
      GEN_REWRITE_CONV I [AND_CLAUSES])) th1) TRUTH in
    CONV_RULE
     (BINDER_CONV(RAND_CONV
        (REWRITE_CONV[RIGHT_EXISTS_AND_THM] THENC
         REWRITE_CONV[EXISTS_IN_INSERT; NOT_IN_EMPTY] THENC
         REWRITE_CONV[FORALL_IN_INSERT; NOT_IN_EMPTY] THENC
         ONCE_DEPTH_CONV VECTOR3_SUB_CONV THENC
         ONCE_DEPTH_CONV VECTOR3_CROSS_CONV THENC
         ONCE_DEPTH_CONV let_CONV THENC
         ONCE_DEPTH_CONV VECTOR3_EQ_0_CONV THENC
         REWRITE_CONV[real_ge] THENC
         ONCE_DEPTH_CONV VECTOR3_DOT_CONV THENC
         ONCE_DEPTH_CONV let_CONV THENC
         ONCE_DEPTH_CONV REAL_RAT5_LE_CONV THENC
         REWRITE_CONV[INSERT_AC] THENC REWRITE_CONV[DISJ_ACI] THENC
         REPEATC(CHANGED_CONV
          (ONCE_REWRITE_CONV[lemma] THENC
           ONCE_DEPTH_CONV(LAND_CONV VECTOR3_DOT_CONV THENC
                           REAL_RAT5_EQ_CONV) THENC
           REWRITE_CONV[])) THENC
         REWRITE_CONV[INTER_EMPTY] THENC
         REWRITE_CONV[INSERT_AC] THENC REWRITE_CONV[DISJ_ACI]
        ))) th2;;

(* ------------------------------------------------------------------------- *)
(* Use this to prove the number of edges per face for each Platonic solid.   *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_LEMMA = Miz3_inline.prove
 (`!x s n. 0 < n /\ ~(x IN s) /\ s HAS_SIZE (n - 1)
           ==> (x INSERT s) HAS_SIZE n`,
  ("@binding:100/platonic.ml:1102:4:CARD_EQ_LEMMA:0", {miz|!(x :?1290159) s n.
    0 < n /\ ~((x :?1290159) IN s) /\ s HAS_SIZE n - 1
    ==> (x :?1290159) INSERT s HAS_SIZE n [1]
proof
  !n x (s :?1290159->bool).
      CARD (s :?1290159->bool) = n - 1
      ==> FINITE (s :?1290159->bool)
      ==> ~(x IN (s :?1290159->bool))
      ==> 0 < n
      ==> FINITE (x INSERT (s :?1290159->bool)) [2]
  proof
    let n be num;
    let x be ?1290159;
    let s be ?1290159->bool;
    assume CARD s = n - 1 [3];
    assume FINITE s [4];
    assume ~(x IN s) [5];
    assume 0 < n [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_INSERT]),6,5,4,3;
  !x (s :?1290159->bool) n.
      CARD (s :?1290159->bool) = n - 1
      ==> FINITE (s :?1290159->bool)
      ==> ~(x IN (s :?1290159->bool))
      ==> 0 < n
      ==> CARD (x INSERT (s :?1290159->bool)) = n [7]
  proof
    let x be ?1290159;
    let s be ?1290159->bool;
    let n be num;
    assume CARD s = n - 1 [8];
    assume FINITE s [9];
    assume ~(x IN s) [10];
    assume 0 < n [11];
    SUC (n - 1) = n [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),11,10,9,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_INSERT]),11,10,9,8,12;
  !(x :?1290159) s n.
      0 < n /\ ~((x :?1290159) IN s) /\ FINITE s /\ CARD s = n - 1
      ==> FINITE ((x :?1290159) INSERT s) /\
          CARD ((x :?1290159) INSERT s) = n [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE]),13;
|miz}));;

let EDGES_PER_FACE_TAC th =
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `CARD  {e:real^3->bool | e face_of f /\ aff_dim(e) = &1}` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[FACE_OF_FACE; FACE_OF_TRANS; FACE_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:real^3->bool` th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  W(fun (_,w) -> REWRITE_TAC[COMPUTE_EDGES_CONV(find_term is_setenum w)]) THEN
  REWRITE_TAC[SET_RULE `x = a \/ x = b <=> x IN {a,b}`] THEN
  REWRITE_TAC[GSYM IN_INSERT; SET_RULE `{x | x IN s} = s`] THEN
  REWRITE_TAC[GSYM SEGMENT_CONVEX_HULL] THEN MATCH_MP_TAC
   (MESON[HAS_SIZE] `s HAS_SIZE n ==> CARD s = n`) THEN
  REPEAT
  (MATCH_MP_TAC CARD_EQ_LEMMA THEN REPEAT CONJ_TAC THENL
    [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
     REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; SEGMENT_EQ; DE_MORGAN_THM] THEN
     REPEAT CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
      `~(a = c /\ b = d) /\ ~(a = d /\ b = c) /\ ~(a = b /\ c = d)
       ==> ~({a,b} = {c,d})`) THEN
     PURE_ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
     CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
     CONV_TAC(ONCE_DEPTH_CONV VECTOR3_EQ_0_CONV) THEN
     REWRITE_TAC[] THEN NO_TAC;
     ALL_TAC]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CONJUNCT1 HAS_SIZE_CLAUSES];;

let TETRAHEDRON_EDGES_PER_FACE = Miz3_inline.prove
 (`!f. f face_of std_tetrahedron /\ aff_dim(f) = &2
       ==> CARD {e | e face_of std_tetrahedron /\ aff_dim(e) = &1 /\
                     e SUBSET f} = 3`,
  ("@binding:100/platonic.ml:1137:4:TETRAHEDRON_EDGES_PER_FACE:0", {miz|!f. (f face_of std_tetrahedron /\ aff_dim f = &2
==> CARD
    {e | e face_of std_tetrahedron /\ aff_dim e = &1 /\ e SUBSET f} =
    3) by EDGES_PER_FACE_TAC TETRAHEDRON_FACETS;
|miz}));;

let CUBE_EDGES_PER_FACE = Miz3_inline.prove
 (`!f. f face_of std_cube /\ aff_dim(f) = &2
       ==> CARD {e | e face_of std_cube /\ aff_dim(e) = &1 /\
                     e SUBSET f} = 4`,
  ("@binding:100/platonic.ml:1143:4:CUBE_EDGES_PER_FACE:0", {miz|!f. (f face_of std_cube /\ aff_dim f = &2
==> CARD {e | e face_of std_cube /\ aff_dim e = &1 /\ e SUBSET f} = 4) by EDGES_PER_FACE_TAC CUBE_FACETS;
|miz}));;

let OCTAHEDRON_EDGES_PER_FACE = Miz3_inline.prove
 (`!f. f face_of std_octahedron /\ aff_dim(f) = &2
       ==> CARD {e | e face_of std_octahedron /\ aff_dim(e) = &1 /\
                     e SUBSET f} = 3`,
  ("@binding:100/platonic.ml:1149:4:OCTAHEDRON_EDGES_PER_FACE:0", {miz|!f. (f face_of std_octahedron /\ aff_dim f = &2
==> CARD {e | e face_of std_octahedron /\ aff_dim e = &1 /\ e SUBSET f} =
    3) by EDGES_PER_FACE_TAC OCTAHEDRON_FACETS;
|miz}));;

let DODECAHEDRON_EDGES_PER_FACE = Miz3_inline.prove
 (`!f. f face_of std_dodecahedron /\ aff_dim(f) = &2
       ==> CARD {e | e face_of std_dodecahedron /\ aff_dim(e) = &1 /\
                     e SUBSET f} = 5`,
  ("@binding:100/platonic.ml:1155:4:DODECAHEDRON_EDGES_PER_FACE:0", {miz|!f.
    f face_of std_dodecahedron /\ aff_dim f = (int_of_num 2)
    ==> CARD
        {e | e face_of std_dodecahedron /\
             aff_dim e = (int_of_num 1) /\
             e SUBSET f} =
        5 [1] by EDGES_PER_FACE_TAC DODECAHEDRON_FACETS;
|miz}));;

let ICOSAHEDRON_EDGES_PER_FACE = Miz3_inline.prove
 (`!f. f face_of std_icosahedron /\ aff_dim(f) = &2
       ==> CARD {e | e face_of std_icosahedron /\ aff_dim(e) = &1 /\
                     e SUBSET f} = 3`,
  ("@binding:100/platonic.ml:1161:4:ICOSAHEDRON_EDGES_PER_FACE:0", {miz|!f.
    f face_of std_icosahedron /\ aff_dim f = (int_of_num 2)
    ==> CARD
        {e | e face_of std_icosahedron /\
             aff_dim e = (int_of_num 1) /\
             e SUBSET f} =
        3 [1] by EDGES_PER_FACE_TAC ICOSAHEDRON_FACETS;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the Platonic solids are all full-dimensional.                   *)
(* ------------------------------------------------------------------------- *)

let POLYTOPE_3D_LEMMA = Miz3_inline.prove
 (`(let a = (z - x) cross (y - x) in
    ~(a = vec 0) /\ ?w. w IN s /\ ~(a dot w = a dot x))
   ==> aff_dim(convex hull (x INSERT y INSERT z INSERT s:real^3->bool)) = &3`,
  ("@binding:100/platonic.ml:1171:4:POLYTOPE_3D_LEMMA:0", {miz|parameter x y z be real^3;
parameter s be real^3->bool;
(let a = (z - x) cross (y - x) in
 ~(a = vec 0) /\ (exists w. w IN s /\ ~(a dot w = a dot x)))
==> aff_dim (convex hull (x INSERT y INSERT z INSERT s)) = &3
proof
  now [sufficient]
    let a be real^3;
    assume (z - x) cross (y - x) = a [hyp];
    thus ~(a = vec 0) /\ (exists w. w IN s /\ ~(a dot w = a dot x))
    ==> aff_dim (convex hull (x INSERT y INSERT z INSERT s)) = &3
    proof
      now [sufficient2]
        let w be real^3;
        assume ~(a = vec 0) [hyp2];
        assume w IN s [hyp3];
        assume ~(a dot w = a dot x) [hyp4];
        thus aff_dim (convex hull (x INSERT y INSERT z INSERT s)) = &3
        proof
          aff_dim (convex hull (x INSERT y INSERT z INSERT s)) <= &3 /\
          &3 <= aff_dim (convex hull (x INSERT y INSERT z INSERT s)) [sufficient3]
          proof
            thus aff_dim (convex hull (x INSERT y INSERT z INSERT s)) <= &3 by REWRITE_TAC [GSYM DIMINDEX_3; AFF_DIM_LE_UNIV];
            thus &3 <= aff_dim (convex hull (x INSERT y INSERT z INSERT s))
            proof
              exists y'. &3 <= y' /\ y' <= aff_dim (x INSERT y INSERT z INSERT s) [sufficient5]
              proof
                take aff_dim {w, x, y, z};
                thus &3 <= aff_dim {w, x, y, z}
                proof
                  &3 <=
                  (if w IN affine hull {x, y, z}
                   then aff_dim {x, y, z}
                   else aff_dim {x, y, z} + &1) [sufficient7]
                  proof
                    cases;
                    suppose w IN affine hull {x, y, z} [case_hyp];
                      w IN {w | a dot w = a dot x} [first]
                      proof
                        ~(a = vec 0) ==> a dot y = a dot x /\ a dot z = a dot x [sufficient12] by (EXPAND_TAC "a" THEN VEC3_TAC), hyp, hyp3, hyp4;
                        a dot y = a dot x /\ a dot z = a dot x [sufficient11] by MATCH_MP_TAC, sufficient12, hyp2;
                        {x, y, z} SUBSET {w | a dot w = a dot x} [sufficient10] by REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM], sufficient11;
                        {x, y, z} SUBSET {w | a dot w = a dot x} /\
                        affine {w | a dot w = a dot x} [sufficient9] by REWRITE_TAC [AFFINE_HYPERPLANE], sufficient10;
                        affine hull {x, y, z} SUBSET {w | a dot w = a dot x} [sufficient8] by MATCH_MP_TAC HULL_MINIMAL, sufficient9;
                      qed by FIRST_X_ASSUM
                        ((o) MATCH_MP_TAC
                           (MATCH_MP (SET_RULE `x IN s ==> s SUBSET t ==> x IN t`))), hyp, hyp2, hyp3, hyp4, case_hyp, sufficient8;
                      w IN {w | a dot w = a dot x} ==> &3 <= aff_dim {x, y, z} [second] by hyp4 from ASM_REWRITE_TAC [IN_ELIM_THM];
                      &3 <= aff_dim {x, y, z} [reduced] by SUBGOAL_THEN `w IN {w:real^3 | a dot w = a dot x}` MP_TAC, hyp, hyp2, hyp3, hyp4, case_hyp, first, second;
                    qed by REWRITE_TAC, case_hyp, reduced;
                    suppose ~(w IN affine hull {x, y, z}) [case_hyp2];
                      ~(z = x) /\ ~(z = y) /\ ~(x = y) /\ ~affine_dependent {x, y, z}
                      ==> &3 <= aff_dim {x, y, z} + &1 [sufficient16]
                      proof
                        assume ~(z = x) /\ ~(z = y) /\ ~(x = y) /\ ~affine_dependent {x, y, z} [hyp5];
                        (&3 :int) <=
                        &(if x IN {y, z}
                          then if y IN {z}
                               then if z IN {} then 0 else SUC 0
                               else SUC (if z IN {} then 0 else SUC 0)
                          else SUC
                               (if y IN {z}
                                then if z IN {} then 0 else SUC 0
                                else SUC (if z IN {} then 0 else SUC 0))) -
                        &1 +
                        &1 [sufficient18] by (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH] THEN INT_ARITH_TAC), hyp, hyp3, hyp4, case_hyp2, hyp5;
                        (&3 :int) <= &(CARD {x, y, z}) - &1 + &1 [sufficient17] by SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY], hyp, hyp3, hyp4, case_hyp2, hyp5, sufficient18;
                      qed by ASM_SIMP_TAC [AFF_DIM_AFFINE_INDEPENDENT], hyp, hyp3, hyp4, case_hyp2, hyp5, sufficient17;
                      ~collinear {z, x, y} ==> &3 <= aff_dim {x, y, z} + &1 [sufficient15] by REWRITE_TAC [COLLINEAR_3_EQ_AFFINE_DEPENDENT; INSERT_AC; DE_MORGAN_THM], sufficient16;
                      ~((z - x) cross (y - x) = vec 0) ==> &3 <= aff_dim {x, y, z} + &1 [sufficient14] by REWRITE_TAC [CROSS_EQ_0; GSYM COLLINEAR_3], sufficient15;
                      ~(a = vec 0) ==> &3 <= aff_dim {x, y, z} + &1 [sufficient13] by EXPAND_TAC "a", hyp, hyp3, hyp4, case_hyp2, sufficient14;
                      &3 <= aff_dim {x, y, z} + &1 [reduced2] by MATCH_MP_TAC, sufficient13, hyp2;
                    qed by REWRITE_TAC, case_hyp2, reduced2;
                  end;
                qed by ONCE_REWRITE_TAC [AFF_DIM_INSERT], sufficient7;
                thus aff_dim {w, x, y, z} <= aff_dim (x INSERT y INSERT z INSERT s)
                proof
                  {w, x, y, z} SUBSET x INSERT y INSERT z INSERT s [sufficient6] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4;
                qed by MATCH_MP_TAC AFF_DIM_SUBSET, sufficient6;
              end;
              &3 <= aff_dim (x INSERT y INSERT z INSERT s) [sufficient4] by MATCH_MP_TAC INT_LE_TRANS, sufficient5;
            qed by REWRITE_TAC [AFF_DIM_CONVEX_HULL], sufficient4;
          end;
        qed by REWRITE_TAC [GSYM INT_LE_ANTISYM], sufficient3;
      end;
    qed by STRIP_TAC, hyp, sufficient2;
  end;
qed by LET_TAC, sufficient;
|miz}));;

let POLYTOPE_FULLDIM_TAC =
  MATCH_MP_TAC POLYTOPE_3D_LEMMA THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_CROSS_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN CONJ_TAC THENL
   [CONV_TAC(RAND_CONV VECTOR3_EQ_0_CONV) THEN REWRITE_TAC[];
    CONV_TAC(ONCE_DEPTH_CONV VECTOR3_DOT_CONV) THEN
    REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC(ONCE_DEPTH_CONV VECTOR3_DOT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_EQ_CONV) THEN
    REWRITE_TAC[]];;

let STD_TETRAHEDRON_FULLDIM = Miz3_inline.prove
 (`aff_dim std_tetrahedron = &3`,
  ("@binding:100/platonic.ml:1208:4:STD_TETRAHEDRON_FULLDIM:0", {miz|aff_dim std_tetrahedron = &3 by (REWRITE_TAC [std_tetrahedron] THEN POLYTOPE_FULLDIM_TAC);
|miz}));;

let STD_CUBE_FULLDIM = Miz3_inline.prove
 (`aff_dim std_cube = &3`,
  ("@binding:100/platonic.ml:1212:4:STD_CUBE_FULLDIM:0", {miz|aff_dim std_cube = &3 by (REWRITE_TAC [std_cube] THEN POLYTOPE_FULLDIM_TAC);
|miz}));;

let STD_OCTAHEDRON_FULLDIM = Miz3_inline.prove
 (`aff_dim std_octahedron = &3`,
  ("@binding:100/platonic.ml:1216:4:STD_OCTAHEDRON_FULLDIM:0", {miz|aff_dim std_octahedron = &3 by (REWRITE_TAC [std_octahedron] THEN POLYTOPE_FULLDIM_TAC);
|miz}));;

let STD_DODECAHEDRON_FULLDIM = Miz3_inline.prove
 (`aff_dim std_dodecahedron = &3`,
  ("@binding:100/platonic.ml:1220:4:STD_DODECAHEDRON_FULLDIM:0", {miz|aff_dim std_dodecahedron = &3 by (REWRITE_TAC [STD_DODECAHEDRON] THEN POLYTOPE_FULLDIM_TAC);
|miz}));;

let STD_ICOSAHEDRON_FULLDIM = Miz3_inline.prove
 (`aff_dim std_icosahedron = &3`,
  ("@binding:100/platonic.ml:1224:4:STD_ICOSAHEDRON_FULLDIM:0", {miz|aff_dim std_icosahedron = &3 by (REWRITE_TAC [STD_ICOSAHEDRON] THEN POLYTOPE_FULLDIM_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complete list of edges for each Platonic solid.                           *)
(* ------------------------------------------------------------------------- *)

let COMPUTE_EDGES_TAC defn fulldim facets =
  GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   (vsubst[lhs(concl defn),`p:real^3->bool`]
      `?f:real^3->bool. (f face_of p /\ aff_dim f = &2) /\
                        (e face_of f /\ aff_dim e = &1)`) THEN
  CONJ_TAC THENL
   [EQ_TAC THENL [STRIP_TAC; MESON_TAC[FACE_OF_TRANS]] THEN
    MP_TAC(ISPECL [lhs(concl defn); `e:real^3->bool`]
        FACE_OF_POLYHEDRON_SUBSET_FACET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[defn] THEN
        MATCH_MP_TAC POLYHEDRON_CONVEX_HULL THEN
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
        CONJ_TAC THEN
        DISCH_THEN(MP_TAC o AP_TERM `aff_dim:(real^3->bool)->int`) THEN
        ASM_REWRITE_TAC[fulldim; AFF_DIM_EMPTY] THEN
        CONV_TAC INT_REDUCE_CONV];
      MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[facet_of] THEN
      REWRITE_TAC[fulldim] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_MESON_TAC[FACE_OF_FACE]];
    REWRITE_TAC[facets] THEN
    REWRITE_TAC[TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`] THEN
    REWRITE_TAC[EXISTS_OR_THM; UNWIND_THM2] THEN
    CONV_TAC(LAND_CONV(DEPTH_BINOP_CONV `\/`
     (fun tm -> REWR_CONV (COMPUTE_EDGES_CONV(rand(rand(lhand tm)))) tm))) THEN
    REWRITE_TAC[INSERT_AC] THEN REWRITE_TAC[DISJ_ACI]];;

let TETRAHEDRON_EDGES = Miz3_inline.prove
 (`!e. e face_of std_tetrahedron /\ aff_dim e = &1 <=>
       e = convex hull {vector[-- &1; -- &1; &1], vector[-- &1; &1; -- &1]} \/
       e = convex hull {vector[-- &1; -- &1; &1], vector[&1; -- &1; -- &1]} \/
       e = convex hull {vector[-- &1; -- &1; &1], vector[&1; &1; &1]} \/
       e = convex hull {vector[-- &1; &1; -- &1], vector[&1; -- &1; -- &1]} \/
       e = convex hull {vector[-- &1; &1; -- &1], vector[&1; &1; &1]} \/
       e = convex hull {vector[&1; -- &1; -- &1], vector[&1; &1; &1]}`,
  ("@binding:100/platonic.ml:1261:4:TETRAHEDRON_EDGES:0", {miz|!e. (e face_of std_tetrahedron /\ aff_dim e = &1 <=>
e = convex hull {vector [-- &1; -- &1; &1], vector [-- &1; &1; -- &1]} \/
e = convex hull {vector [-- &1; -- &1; &1], vector [&1; -- &1; -- &1]} \/
e = convex hull {vector [-- &1; -- &1; &1], vector [&1; &1; &1]} \/
e = convex hull {vector [-- &1; &1; -- &1], vector [&1; -- &1; -- &1]} \/
e = convex hull {vector [-- &1; &1; -- &1], vector [&1; &1; &1]} \/
e = convex hull {vector [&1; -- &1; -- &1], vector [&1; &1; &1]}) by COMPUTE_EDGES_TAC std_tetrahedron STD_TETRAHEDRON_FULLDIM TETRAHEDRON_FACETS;
|miz}));;

let CUBE_EDGES = Miz3_inline.prove
 (`!e. e face_of std_cube /\ aff_dim e = &1 <=>
       e = convex hull {vector[-- &1; -- &1; -- &1], vector[-- &1; -- &1; &1]} \/
       e = convex hull {vector[-- &1; -- &1; -- &1], vector[-- &1; &1; -- &1]} \/
       e = convex hull {vector[-- &1; -- &1; -- &1], vector[&1; -- &1; -- &1]} \/
       e = convex hull {vector[-- &1; -- &1; &1], vector[-- &1; &1; &1]} \/
       e = convex hull {vector[-- &1; -- &1; &1], vector[&1; -- &1; &1]} \/
       e = convex hull {vector[-- &1; &1; -- &1], vector[-- &1; &1; &1]} \/
       e = convex hull {vector[-- &1; &1; -- &1], vector[&1; &1; -- &1]} \/
       e = convex hull {vector[-- &1; &1; &1], vector[&1; &1; &1]} \/
       e = convex hull {vector[&1; -- &1; -- &1], vector[&1; -- &1; &1]} \/
       e = convex hull {vector[&1; -- &1; -- &1], vector[&1; &1; -- &1]} \/
       e = convex hull {vector[&1; -- &1; &1], vector[&1; &1; &1]} \/
       e = convex hull {vector[&1; &1; -- &1], vector[&1; &1; &1]}`,
  ("@binding:100/platonic.ml:1272:4:CUBE_EDGES:0", {miz|!e. (e face_of std_cube /\ aff_dim e = &1 <=>
e =
convex hull {vector [-- &1; -- &1; -- &1], vector [-- &1; -- &1; &1]} \/
e =
convex hull {vector [-- &1; -- &1; -- &1], vector [-- &1; &1; -- &1]} \/
e =
convex hull {vector [-- &1; -- &1; -- &1], vector [&1; -- &1; -- &1]} \/
e = convex hull {vector [-- &1; -- &1; &1], vector [-- &1; &1; &1]} \/
e = convex hull {vector [-- &1; -- &1; &1], vector [&1; -- &1; &1]} \/
e = convex hull {vector [-- &1; &1; -- &1], vector [-- &1; &1; &1]} \/
e = convex hull {vector [-- &1; &1; -- &1], vector [&1; &1; -- &1]} \/
e = convex hull {vector [-- &1; &1; &1], vector [&1; &1; &1]} \/
e = convex hull {vector [&1; -- &1; -- &1], vector [&1; -- &1; &1]} \/
e = convex hull {vector [&1; -- &1; -- &1], vector [&1; &1; -- &1]} \/
e = convex hull {vector [&1; -- &1; &1], vector [&1; &1; &1]} \/
e = convex hull {vector [&1; &1; -- &1], vector [&1; &1; &1]}) by COMPUTE_EDGES_TAC std_cube STD_CUBE_FULLDIM CUBE_FACETS;
|miz}));;

let OCTAHEDRON_EDGES = Miz3_inline.prove
 (`!e. e face_of std_octahedron /\ aff_dim e = &1 <=>
       e = convex hull {vector[-- &1; &0; &0], vector[&0; -- &1; &0]} \/
       e = convex hull {vector[-- &1; &0; &0], vector[&0; &1; &0]} \/
       e = convex hull {vector[-- &1; &0; &0], vector[&0; &0; -- &1]} \/
       e = convex hull {vector[-- &1; &0; &0], vector[&0; &0; &1]} \/
       e = convex hull {vector[&1; &0; &0], vector[&0; -- &1; &0]} \/
       e = convex hull {vector[&1; &0; &0], vector[&0; &1; &0]} \/
       e = convex hull {vector[&1; &0; &0], vector[&0; &0; -- &1]} \/
       e = convex hull {vector[&1; &0; &0], vector[&0; &0; &1]} \/
       e = convex hull {vector[&0; -- &1; &0], vector[&0; &0; -- &1]} \/
       e = convex hull {vector[&0; -- &1; &0], vector[&0; &0; &1]} \/
       e = convex hull {vector[&0; &1; &0], vector[&0; &0; -- &1]} \/
       e = convex hull {vector[&0; &1; &0], vector[&0; &0; &1]}`,
   ("@binding:100/platonic.ml:1289:4:OCTAHEDRON_EDGES:0", {miz|!e. (e face_of std_octahedron /\ aff_dim e = &1 <=>
e = convex hull {vector [-- &1; &0; &0], vector [&0; -- &1; &0]} \/
e = convex hull {vector [-- &1; &0; &0], vector [&0; &1; &0]} \/
e = convex hull {vector [-- &1; &0; &0], vector [&0; &0; -- &1]} \/
e = convex hull {vector [-- &1; &0; &0], vector [&0; &0; &1]} \/
e = convex hull {vector [&1; &0; &0], vector [&0; -- &1; &0]} \/
e = convex hull {vector [&1; &0; &0], vector [&0; &1; &0]} \/
e = convex hull {vector [&1; &0; &0], vector [&0; &0; -- &1]} \/
e = convex hull {vector [&1; &0; &0], vector [&0; &0; &1]} \/
e = convex hull {vector [&0; -- &1; &0], vector [&0; &0; -- &1]} \/
e = convex hull {vector [&0; -- &1; &0], vector [&0; &0; &1]} \/
e = convex hull {vector [&0; &1; &0], vector [&0; &0; -- &1]} \/
e = convex hull {vector [&0; &1; &0], vector [&0; &0; &1]}) by COMPUTE_EDGES_TAC std_octahedron STD_OCTAHEDRON_FULLDIM OCTAHEDRON_FACETS;
|miz}));;

let DODECAHEDRON_EDGES = Miz3_inline.prove
 (`!e. e face_of std_dodecahedron /\ aff_dim e = &1 <=>
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[-- &1; -- &1; &1]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[-- &1; &1; &1]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[-- &1; -- &1; -- &1]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[-- &1; &1; -- &1]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&1; -- &1; -- &1]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&1; -- &1; &1]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&1; &1; -- &1]} \/
       e = convex hull {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&1; &1; &1]} \/
       e = convex hull {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[-- &1; -- &1; -- &1]} \/
       e = convex hull {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[-- &1; -- &1; &1]} \/
       e = convex hull {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[-- &1; &1; -- &1]} \/
       e = convex hull {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[-- &1; &1; &1]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[&1; -- &1; &1]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)], vector[&1; &1; &1]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[&1; -- &1; -- &1]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[&1; &1; -- &1]} \/
       e = convex hull {vector[-- &1; -- &1; -- &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; -- &1; &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; &1; -- &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; &1; &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; -- &1; -- &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; -- &1; &1], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; &1; -- &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; &1; &1], vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)], vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]}`,
  ("@binding:100/platonic.ml:1306:4:DODECAHEDRON_EDGES:0", {miz|!e.
    (e face_of std_dodecahedron /\ aff_dim e = (int_of_num 1)) =
    (e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_neg (real_of_num 1); (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_neg (real_of_num 1); (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1); real_neg (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1); (real_of_num 1); real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector [(real_of_num 1); (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_neg (real_of_num 1); (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [real_neg (real_of_num 1); (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 1); real_neg (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector [(real_of_num 1); (real_of_num 1); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 1); (real_of_num 1); real_neg (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1); real_neg (real_of_num 1);
       (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1); (real_of_num 1);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1); (real_of_num 1); (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1); real_neg (real_of_num 1);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1); real_neg (real_of_num 1); (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1); (real_of_num 1); real_neg (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector [(real_of_num 1); (real_of_num 1); (real_of_num 1)],
      vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 0);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)));
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]}) [1] by COMPUTE_EDGES_TAC STD_DODECAHEDRON STD_DODECAHEDRON_FULLDIM
  DODECAHEDRON_FACETS;
|miz}));;

let ICOSAHEDRON_EDGES = Miz3_inline.prove
 (`!e. e face_of std_icosahedron /\ aff_dim e = &1 <=>
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1], vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1], vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1], vector[-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1], vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1], vector[-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1], vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1], vector[&1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1], vector[&1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       e = convex hull {vector[-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0], vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&1; &1 / &2 + &1 / &2 * sqrt (&5); &0], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)], vector[&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       e = convex hull {vector[&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)], vector[&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]}`,
  ("@binding:100/platonic.ml:1341:4:ICOSAHEDRON_EDGES:0", {miz|!e.
    (e face_of std_icosahedron /\ aff_dim e = (int_of_num 1)) =
    (e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0);
       real_neg (real_of_num 1)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0); (real_of_num 1)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5))); (real_of_num 0)],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (real_mul (real_div (real_neg (real_of_num 1)) (real_of_num 2))
       (sqrt (real_of_num 5)))]} \/
     e =
     convex hull
     {vector
      [(real_of_num 0); real_neg (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))],
      vector
      [(real_of_num 0); (real_of_num 1);
       real_add (real_div (real_of_num 1) (real_of_num 2))
       (real_mul (real_div (real_of_num 1) (real_of_num 2))
       (sqrt (real_of_num 5)))]}) [1] by COMPUTE_EDGES_TAC STD_ICOSAHEDRON STD_ICOSAHEDRON_FULLDIM ICOSAHEDRON_FACETS;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Enumerate all the vertices.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPUTE_VERTICES_TAC defn fulldim edges =
  GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   (vsubst[lhs(concl defn),`p:real^3->bool`]
      `?e:real^3->bool. (e face_of p /\ aff_dim e = &1) /\
                        (v face_of e /\ aff_dim v = &0)`) THEN
  CONJ_TAC THENL
   [EQ_TAC THENL [STRIP_TAC; MESON_TAC[FACE_OF_TRANS]] THEN
    MP_TAC(ISPECL [lhs(concl defn); `v:real^3->bool`]
        FACE_OF_POLYHEDRON_SUBSET_FACET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[defn] THEN
        MATCH_MP_TAC POLYHEDRON_CONVEX_HULL THEN
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
        CONJ_TAC THEN
        DISCH_THEN(MP_TAC o AP_TERM `aff_dim:(real^3->bool)->int`) THEN
        ASM_REWRITE_TAC[fulldim; AFF_DIM_EMPTY] THEN
        CONV_TAC INT_REDUCE_CONV];
      REWRITE_TAC[facet_of] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:real^3->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`f:real^3->bool`; `v:real^3->bool`]
        FACE_OF_POLYHEDRON_SUBSET_FACET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FACE_OF_POLYHEDRON_POLYHEDRON THEN
        FIRST_ASSUM(fun th ->
          EXISTS_TAC (rand(concl th)) THEN
          CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
        REWRITE_TAC[defn] THEN
        MATCH_MP_TAC POLYHEDRON_CONVEX_HULL THEN
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
        ASM_MESON_TAC[FACE_OF_FACE];
        DISCH_THEN(MP_TAC o AP_TERM `aff_dim:(real^3->bool)->int`) THEN
        ASM_REWRITE_TAC[fulldim; AFF_DIM_EMPTY] THEN
        CONV_TAC INT_REDUCE_CONV;
        DISCH_THEN(MP_TAC o AP_TERM `aff_dim:(real^3->bool)->int`) THEN
        ASM_REWRITE_TAC[fulldim; AFF_DIM_EMPTY] THEN
        CONV_TAC INT_REDUCE_CONV];
      MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[facet_of] THEN
      ASM_REWRITE_TAC[fulldim] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_MESON_TAC[FACE_OF_FACE; FACE_OF_TRANS]];
    REWRITE_TAC[edges] THEN
    REWRITE_TAC[TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`] THEN
    REWRITE_TAC[EXISTS_OR_THM; UNWIND_THM2] THEN
    REWRITE_TAC[AFF_DIM_EQ_0; RIGHT_AND_EXISTS_THM] THEN
    ONCE_REWRITE_TAC[MESON[]
     `v face_of s /\ v = {a} <=> {a} face_of s /\ v = {a}`] THEN
    REWRITE_TAC[GSYM SEGMENT_CONVEX_HULL; FACE_OF_SING] THEN
    REWRITE_TAC[EXTREME_POINT_OF_SEGMENT] THEN
    REWRITE_TAC[TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`] THEN
    REWRITE_TAC[EXISTS_OR_THM; UNWIND_THM2] THEN
    REWRITE_TAC[DISJ_ACI]];;

let TETRAHEDRON_VERTICES = Miz3_inline.prove
 (`!v. v face_of std_tetrahedron /\ aff_dim v = &0 <=>
       v = {vector [-- &1; -- &1; &1]} \/
       v = {vector [-- &1; &1; -- &1]} \/
       v = {vector [&1; -- &1; -- &1]} \/
       v = {vector [&1; &1; &1]}`,
  ("@binding:100/platonic.ml:1434:4:TETRAHEDRON_VERTICES:0", {miz|!v. (v face_of std_tetrahedron /\ aff_dim v = &0 <=>
v = {vector [-- &1; -- &1; &1]} \/
v = {vector [-- &1; &1; -- &1]} \/
v = {vector [&1; -- &1; -- &1]} \/
v = {vector [&1; &1; &1]}) by COMPUTE_VERTICES_TAC std_tetrahedron STD_TETRAHEDRON_FULLDIM
  TETRAHEDRON_EDGES;
|miz}));;

let CUBE_VERTICES = Miz3_inline.prove
 (`!v. v face_of std_cube /\ aff_dim v = &0 <=>
       v = {vector [-- &1; -- &1; -- &1]} \/
       v = {vector [-- &1; -- &1; &1]} \/
       v = {vector [-- &1; &1; -- &1]} \/
       v = {vector [-- &1; &1; &1]} \/
       v = {vector [&1; -- &1; -- &1]} \/
       v = {vector [&1; -- &1; &1]} \/
       v = {vector [&1; &1; -- &1]} \/
       v = {vector [&1; &1; &1]}`,
  ("@binding:100/platonic.ml:1443:4:CUBE_VERTICES:0", {miz|!v. (v face_of std_cube /\ aff_dim v = &0 <=>
v = {vector [-- &1; -- &1; -- &1]} \/
v = {vector [-- &1; -- &1; &1]} \/
v = {vector [-- &1; &1; -- &1]} \/
v = {vector [-- &1; &1; &1]} \/
v = {vector [&1; -- &1; -- &1]} \/
v = {vector [&1; -- &1; &1]} \/
v = {vector [&1; &1; -- &1]} \/
v = {vector [&1; &1; &1]}) by COMPUTE_VERTICES_TAC std_cube STD_CUBE_FULLDIM CUBE_EDGES;
|miz}));;

let OCTAHEDRON_VERTICES = Miz3_inline.prove
 (`!v. v face_of std_octahedron /\ aff_dim v = &0 <=>
       v = {vector [-- &1; &0; &0]} \/
       v = {vector [&1; &0; &0]} \/
       v = {vector [&0; -- &1; &0]} \/
       v = {vector [&0; &1; &0]} \/
       v = {vector [&0; &0; -- &1]} \/
       v = {vector [&0; &0; &1]}`,
   ("@binding:100/platonic.ml:1456:4:OCTAHEDRON_VERTICES:0", {miz|!v. (v face_of std_octahedron /\ aff_dim v = &0 <=>
v = {vector [-- &1; &0; &0]} \/
v = {vector [&1; &0; &0]} \/
v = {vector [&0; -- &1; &0]} \/
v = {vector [&0; &1; &0]} \/
v = {vector [&0; &0; -- &1]} \/
v = {vector [&0; &0; &1]}) by COMPUTE_VERTICES_TAC std_octahedron STD_OCTAHEDRON_FULLDIM OCTAHEDRON_EDGES;
|miz}));;

let DODECAHEDRON_VERTICES = Miz3_inline.prove
 (`!v. v face_of std_dodecahedron /\ aff_dim v = &0 <=>
       v = {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       v = {vector[-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       v = {vector[-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       v = {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       v = {vector[&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       v = {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       v = {vector[&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector[-- &1; -- &1; -- &1]} \/
       v = {vector[-- &1; -- &1; &1]} \/
       v = {vector[-- &1; &1; -- &1]} \/
       v = {vector[-- &1; &1; &1]} \/
       v = {vector[&1; -- &1; -- &1]} \/
       v = {vector[&1; -- &1; &1]} \/
       v = {vector[&1; &1; -- &1]} \/
       v = {vector[&1; &1; &1]} \/
       v = {vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector[&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       v = {vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector[&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]}`,
  ("@binding:100/platonic.ml:1467:4:DODECAHEDRON_VERTICES:0", {miz|!v. (v face_of std_dodecahedron /\ aff_dim v = &0 <=>
v =
{vector
 [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
  -- &1 / &2 + &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
  &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [-- &1 / &2 + &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
v =
{vector
 [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
v =
{vector
 [&1 / &2 + -- &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
v =
{vector
 [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
v =
{vector
 [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v = {vector [-- &1; -- &1; -- &1]} \/
v = {vector [-- &1; -- &1; &1]} \/
v = {vector [-- &1; &1; -- &1]} \/
v = {vector [-- &1; &1; &1]} \/
v = {vector [&1; -- &1; -- &1]} \/
v = {vector [&1; -- &1; &1]} \/
v = {vector [&1; &1; -- &1]} \/
v = {vector [&1; &1; &1]} \/
v =
{vector
 [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
  -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v =
{vector
 [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)]}) by COMPUTE_VERTICES_TAC STD_DODECAHEDRON STD_DODECAHEDRON_FULLDIM
  DODECAHEDRON_EDGES;
|miz}));;

let ICOSAHEDRON_VERTICES = Miz3_inline.prove
 (`!v. v face_of std_icosahedron /\ aff_dim v = &0 <=>
       v = {vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} \/
       v = {vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1]} \/
       v = {vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1]} \/
       v = {vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1]} \/
       v = {vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       v = {vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       v = {vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
       v = {vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
       v = {vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
       v = {vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
       v = {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]}`,
  ("@binding:100/platonic.ml:1492:4:ICOSAHEDRON_VERTICES:0", {miz|!v. (v face_of std_icosahedron /\ aff_dim v = &0 <=>
v = {vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} \/
v = {vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1]} \/
v = {vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1]} \/
v = {vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1]} \/
v = {vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
v = {vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
v = {vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0]} \/
v = {vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0]} \/
v = {vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v = {vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)]} \/
v = {vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)]} \/
v = {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)]}) by COMPUTE_VERTICES_TAC STD_ICOSAHEDRON STD_ICOSAHEDRON_FULLDIM
  ICOSAHEDRON_EDGES;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Number of edges meeting at each vertex.                                   *)
(* ------------------------------------------------------------------------- *)

let EDGES_PER_VERTEX_TAC defn edges verts =
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   (vsubst[lhs(concl defn),`p:real^3->bool`]
     `CARD {e | (e face_of p /\ aff_dim(e) = &1) /\
                (v:real^3->bool) face_of e}`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[FACE_OF_FACE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `v:real^3->bool` verts) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[edges] THEN
  REWRITE_TAC[SET_RULE
   `{e | (P e \/ Q e) /\ R e} =
    {e | P e /\ R e} UNION {e | Q e /\ R e}`] THEN
  REWRITE_TAC[MESON[FACE_OF_SING]
   `e = a /\ {x} face_of e <=> e = a /\ x extreme_point_of a`] THEN
  REWRITE_TAC[GSYM SEGMENT_CONVEX_HULL; EXTREME_POINT_OF_SEGMENT] THEN
  ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_EQ_0_CONV) THEN
  REWRITE_TAC[EMPTY_GSPEC; UNION_EMPTY] THEN
  REWRITE_TAC[SET_RULE `{x | x = a} = {a}`] THEN
  REWRITE_TAC[SET_RULE `{x} UNION s = x INSERT s`] THEN MATCH_MP_TAC
   (MESON[HAS_SIZE] `s HAS_SIZE n ==> CARD s = n`) THEN
  REPEAT
  (MATCH_MP_TAC CARD_EQ_LEMMA THEN REPEAT CONJ_TAC THENL
    [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
     REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM; SEGMENT_EQ] THEN
     REPEAT CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
      `~(a = c /\ b = d) /\ ~(a = d /\ b = c) /\ ~(a = b /\ c = d)
       ==> ~({a,b} = {c,d})`) THEN
     PURE_ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
     CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
     CONV_TAC(ONCE_DEPTH_CONV VECTOR3_EQ_0_CONV) THEN
     REWRITE_TAC[] THEN NO_TAC;
     ALL_TAC]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CONJUNCT1 HAS_SIZE_CLAUSES];;

let TETRAHEDRON_EDGES_PER_VERTEX = Miz3_inline.prove
 (`!v. v face_of std_tetrahedron /\ aff_dim(v) = &0
       ==> CARD {e | e face_of std_tetrahedron /\ aff_dim(e) = &1 /\
                     v SUBSET e} = 3`,
  ("@binding:100/platonic.ml:1554:4:TETRAHEDRON_EDGES_PER_VERTEX:0", {miz|!v. (v face_of std_tetrahedron /\ aff_dim v = &0
==> CARD
    {e | e face_of std_tetrahedron /\ aff_dim e = &1 /\ v SUBSET e} =
    3) by EDGES_PER_VERTEX_TAC std_tetrahedron TETRAHEDRON_EDGES TETRAHEDRON_VERTICES;
|miz}));;

let CUBE_EDGES_PER_VERTEX = Miz3_inline.prove
 (`!v. v face_of std_cube /\ aff_dim(v) = &0
       ==> CARD {e | e face_of std_cube /\ aff_dim(e) = &1 /\
                     v SUBSET e} = 3`,
  ("@binding:100/platonic.ml:1561:4:CUBE_EDGES_PER_VERTEX:0", {miz|!v. (v face_of std_cube /\ aff_dim v = &0
==> CARD {e | e face_of std_cube /\ aff_dim e = &1 /\ v SUBSET e} = 3) by EDGES_PER_VERTEX_TAC std_cube CUBE_EDGES CUBE_VERTICES;
|miz}));;

let OCTAHEDRON_EDGES_PER_VERTEX = Miz3_inline.prove
 (`!v. v face_of std_octahedron /\ aff_dim(v) = &0
       ==> CARD {e | e face_of std_octahedron /\ aff_dim(e) = &1 /\
                     v SUBSET e} = 4`,
  ("@binding:100/platonic.ml:1568:4:OCTAHEDRON_EDGES_PER_VERTEX:0", {miz|!v. (v face_of std_octahedron /\ aff_dim v = &0
==> CARD {e | e face_of std_octahedron /\ aff_dim e = &1 /\ v SUBSET e} =
    4) by EDGES_PER_VERTEX_TAC std_octahedron OCTAHEDRON_EDGES OCTAHEDRON_VERTICES;
|miz}));;

let DODECAHEDRON_EDGES_PER_VERTEX = Miz3_inline.prove
 (`!v. v face_of std_dodecahedron /\ aff_dim(v) = &0
       ==> CARD {e | e face_of std_dodecahedron /\ aff_dim(e) = &1 /\
                     v SUBSET e} = 3`,
  ("@binding:100/platonic.ml:1575:4:DODECAHEDRON_EDGES_PER_VERTEX:0", {miz|!v.
    v face_of std_dodecahedron /\ aff_dim v = (int_of_num 0)
    ==> CARD
        {e | e face_of std_dodecahedron /\
             aff_dim e = (int_of_num 1) /\
             v SUBSET e} =
        3 [1] by EDGES_PER_VERTEX_TAC STD_DODECAHEDRON DODECAHEDRON_EDGES
  DODECAHEDRON_VERTICES;
|miz}));;

let ICOSAHEDRON_EDGES_PER_VERTEX = Miz3_inline.prove
 (`!v. v face_of std_icosahedron /\ aff_dim(v) = &0
       ==> CARD {e | e face_of std_icosahedron /\ aff_dim(e) = &1 /\
                     v SUBSET e} = 5`,
  ("@binding:100/platonic.ml:1582:4:ICOSAHEDRON_EDGES_PER_VERTEX:0", {miz|!v.
    v face_of std_icosahedron /\ aff_dim v = (int_of_num 0)
    ==> CARD
        {e | e face_of std_icosahedron /\
             aff_dim e = (int_of_num 1) /\
             v SUBSET e} =
        5 [1] by EDGES_PER_VERTEX_TAC STD_ICOSAHEDRON ICOSAHEDRON_EDGES ICOSAHEDRON_VERTICES;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Number of Platonic solids.                                                *)
(* ------------------------------------------------------------------------- *)

let MULTIPLE_COUNTING_LEMMA = Miz3_inline.prove
 (`!R:A->B->bool s t.
        FINITE s /\ FINITE t /\
        (!x. x IN s ==> CARD {y | y IN t /\ R x y} = m) /\
        (!y. y IN t ==> CARD {x | x IN s /\ R x y} = n)
        ==> m * CARD s = n * CARD t`,
  ("@binding:100/platonic.ml:1593:4:MULTIPLE_COUNTING_LEMMA:0", {miz|parameter m n be num;
!(R:A->B->bool) s t. (FINITE s /\
FINITE t /\
(forall x. x IN s ==> CARD {y | y IN t /\ R x y} = m) /\
(forall y. y IN t ==> CARD {x | x IN s /\ R x y} = n)
==> m * CARD s = n * CARD t)
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\
  FINITE t /\
  (forall x. x IN s ==> CARD {y | y IN t /\ R x y} = m) /\
  (forall y. y IN t ==> CARD {x | x IN s /\ R x y} = n) [hyp];
  (FINITE s /\ FINITE t
   ==> nsum s (\x. nsum {y | y IN t /\ R x y} (\y. (\x y. 1) x y)) =
       nsum t (\y. nsum {x | x IN s /\ R x y} (\x. (\x y. 1) x y)))
  ==> m * CARD s = n * CARD t [sufficient] by (ASM_SIMP_TAC [NSUM_CONST; FINITE_RESTRICT] THEN ARITH_TAC), hyp;
qed by MP_TAC
  (ISPECL
     [`R:A->B->bool`;
     `\x:A y:B. 1`;
     `s:A->bool`;
     `t:B->bool`] NSUM_NSUM_RESTRICT), hyp, sufficient;
|miz}));;

let SIZE_ZERO_DIMENSIONAL_FACES = Miz3_inline.prove
 (`!s:real^N->bool.
        polyhedron s
        ==> CARD {f | f face_of s /\ aff_dim f = &0} =
            CARD {v | v extreme_point_of s} /\
            (FINITE {f | f face_of s /\ aff_dim f = &0} <=>
             FINITE {v | v extreme_point_of s}) /\
            (!n. {f | f face_of s /\ aff_dim f = &0} HAS_SIZE n <=>
                 {v | v extreme_point_of s} HAS_SIZE n)`,
  ("@binding:100/platonic.ml:1604:4:SIZE_ZERO_DIMENSIONAL_FACES:0", {miz|!(s:real^N->bool). (polyhedron s
==> CARD {f | f face_of s /\ aff_dim f = &0} =
    CARD {v' | v' extreme_point_of s} /\
    (FINITE {f | f face_of s /\ aff_dim f = &0} <=>
     FINITE {v' | v' extreme_point_of s}) /\
    (forall n.
         {f | f face_of s /\ aff_dim f = &0} HAS_SIZE n <=>
         {v' | v' extreme_point_of s} HAS_SIZE n))
proof
  forall (s :real^N->bool).
      polyhedron (s :real^N->bool)
      ==> (forall n.
               CARD {f | f face_of (s :real^N->bool) /\ aff_dim f = &0} =
               CARD {v' | v' extreme_point_of (s :real^N->bool)} /\
               (FINITE
                {f | f face_of (s :real^N->bool) /\ aff_dim f = &0} <=>
                FINITE {v' | v' extreme_point_of (s :real^N->bool)}) /\
               ({f | f face_of (s :real^N->bool) /\ aff_dim f = &0} HAS_SIZE
                n <=>
                {v' | v' extreme_point_of (s :real^N->bool)} HAS_SIZE n)) [sufficient]
  proof
    let s be real^N->bool;
    assume polyhedron s [hyp];
    {f | f face_of s /\ aff_dim f = &0} =
    IMAGE (\v. {v}) {v' | v' extreme_point_of s} [first]
    proof
      forall y. y face_of s /\ aff_dim y = &0 ==> (exists x. {x} = y) [sufficient4] by (REWRITE_TAC [AFF_DIM_EQ_0] THEN MESON_TAC []), hyp;
      (forall y.
           y IN {f | f face_of s /\ aff_dim f = &0}
           ==> (exists x. (\v. {v}) x = y)) /\
      (forall x.
           (\v. {v}) x IN {f | f face_of s /\ aff_dim f = &0} <=>
           x IN {v' | v' extreme_point_of s}) [sufficient3] by REWRITE_TAC [AFF_DIM_SING; FACE_OF_SING; IN_ELIM_THM], sufficient4;
      IMAGE (\v. {v}) {v' | v' extreme_point_of s} =
      {f | f face_of s /\ aff_dim f = &0} [sufficient2] by MATCH_MP_TAC SURJECTIVE_IMAGE_EQ, sufficient3;
    qed by CONV_TAC SYM_CONV, hyp, sufficient2;
    forall n.
        CARD (IMAGE (\v. {v}) {v' | v' extreme_point_of s}) =
        CARD {v' | v' extreme_point_of s} /\
        (FINITE (IMAGE (\v. {v}) {v' | v' extreme_point_of s}) <=>
         FINITE {v' | v' extreme_point_of s}) /\
        (IMAGE (\v. {v}) {v' | v' extreme_point_of s} HAS_SIZE n <=>
         {v' | v' extreme_point_of s} HAS_SIZE n) [second]
    proof
      CARD (IMAGE (\v. {v}) {v' | v' extreme_point_of s}) =
      CARD {v' | v' extreme_point_of s} [branch]
      proof
        (forall x y.
             x IN {v' | v' extreme_point_of s} /\
             y IN {v' | v' extreme_point_of s} /\
             (\v. {v}) x = (\v. {v}) y
             ==> x = y) /\
        FINITE {v' | v' extreme_point_of s} [sufficient5] by (ASM_SIMP_TAC [FINITE_POLYHEDRON_EXTREME_POINTS] THEN SET_TAC []), hyp;
      qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient5;
      FINITE (IMAGE (\v. {v}) {v' | v' extreme_point_of s}) <=>
      FINITE {v' | v' extreme_point_of s} [branch2]
      proof
        forall x y.
            x IN {v' | v' extreme_point_of s} /\
            y IN {v' | v' extreme_point_of s} /\
            (\v. {v}) x = (\v. {v}) y
            ==> x = y [sufficient6] by (ASM_SIMP_TAC [FINITE_POLYHEDRON_EXTREME_POINTS] THEN SET_TAC []), hyp;
      qed by MATCH_MP_TAC FINITE_IMAGE_INJ_EQ, sufficient6;
      now [branch3]
        let n be num;
        thus IMAGE (\v. {v}) {v' | v' extreme_point_of s} HAS_SIZE n <=>
        {v' | v' extreme_point_of s} HAS_SIZE n
        proof
          forall x y.
              x IN {v' | v' extreme_point_of s} /\
              y IN {v' | v' extreme_point_of s} /\
              (\v. {v}) x = (\v. {v}) y
              ==> x = y [sufficient7] by (ASM_SIMP_TAC [FINITE_POLYHEDRON_EXTREME_POINTS] THEN SET_TAC []), hyp;
        qed by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ_EQ, sufficient7;
      end;
    qed by REPEAT STRIP_TAC, hyp, branch, branch2, branch3;
  qed by SUBGOAL_THEN
    `{f | f face_of s /\ aff_dim f = &0} =
                  IMAGE (\v:real^N. {v}) {v | v extreme_point_of s}`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [RIGHT_AND_FORALL_THM], sufficient;
|miz}));;

let PLATONIC_SOLIDS_LIMITS = Miz3_inline.prove
 (`!p:real^3->bool m n.
    polytope p /\ aff_dim p = &3 /\
    (!f. f face_of p /\ aff_dim(f) = &2
         ==> CARD {e | e face_of p /\ aff_dim(e) = &1 /\ e SUBSET f} = m) /\
    (!v. v face_of p /\ aff_dim(v) = &0
         ==> CARD {e | e face_of p /\ aff_dim(e) = &1 /\ v SUBSET e} = n)
    ==> m = 3 /\ n = 3 \/       // Tetrahedron
        m = 4 /\ n = 3 \/       // Cube
        m = 3 /\ n = 4 \/       // Octahedron
        m = 5 /\ n = 3 \/       // Dodecahedron
        m = 3 /\ n = 5          // Icosahedron`,
  ("@binding:100/platonic.ml:1626:4:PLATONIC_SOLIDS_LIMITS:0", {miz|!p m n.
    polytope p /\
    aff_dim p = (int_of_num 3) /\
    (!f.
         f face_of p /\ aff_dim f = (int_of_num 2)
         ==> CARD
             {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                  aff_dim (e :real^3->bool) =
                                  (int_of_num 1) /\
                                  (e :real^3->bool) SUBSET f} =
             m) /\
    (!v.
         v face_of p /\ aff_dim v = (int_of_num 0)
         ==> CARD
             {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                  aff_dim (e :real^3->bool) =
                                  (int_of_num 1) /\
                                  v SUBSET (e :real^3->bool)} =
             n)
    ==> m = 3 /\ n = 3 \/
        m = 4 /\ n = 3 \/
        m = 3 /\ n = 4 \/
        m = 5 /\ n = 3 \/
        m = 3 /\ n = 5 [1]
proof
  !p m n.
      (!v.
           v face_of p /\ aff_dim v = (int_of_num 0)
           ==> CARD
               {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                    aff_dim (e :real^3->bool) =
                                    (int_of_num 1) /\
                                    v SUBSET (e :real^3->bool)} =
               n)
      ==> (!f.
               f face_of p /\ aff_dim f = (int_of_num 2)
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) =
                                        (int_of_num 1) /\
                                        (e :real^3->bool) SUBSET f} =
                   m)
      ==> aff_dim p = (int_of_num 3)
      ==> polytope p
      ==> m = 3 /\ n = 3 \/
          m = 4 /\ n = 3 \/
          m = 3 /\ n = 4 \/
          m = 5 /\ n = 3 \/
          m = 3 /\ n = 5 [2]
  proof
    let p be real^3->bool;
    let m n be num;
    assume !v.
               v face_of p /\ aff_dim v = (int_of_num 0)
               ==> CARD
                   {e | e face_of p /\
                        aff_dim e = (int_of_num 1) /\
                        v SUBSET e} =
                   n [3];
    assume !f.
               f face_of p /\ aff_dim f = (int_of_num 2)
               ==> CARD
                   {e | e face_of p /\
                        aff_dim e = (int_of_num 1) /\
                        e SUBSET f} =
                   m [4];
    assume aff_dim p = (int_of_num 3) [5];
    assume polytope p [6];
    !e.
    e face_of p /\ aff_dim e = (int_of_num 1)
    ==> CARD {x | x face_of p /\ aff_dim x = (int_of_num 2) /\ e SUBSET x} =
    2 [7]
    proof
      let e be real^3->bool;
      aff_dim e = (int_of_num 1)
      ==> e face_of p
      ==> CARD
          {x | x face_of p /\ aff_dim x = (int_of_num 2) /\ e SUBSET x} =
          2 [8]
      proof
        assume aff_dim e = (int_of_num 1) [9];
        assume e face_of p [10];
        (aff_dim :(real^3->bool)->int) {} = (int_of_num 1)
        ==> {} face_of p
        ==> F [11]
        proof
          assume (aff_dim :(real^3->bool)->int) {} = (int_of_num 1) [12];
          assume {} face_of p [13];
          int_neg (int_of_num 1) = (int_of_num 1) ==> F [14]
          proof
            assume int_neg (int_of_num 1) = (int_of_num 1) [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,3,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFF_DIM_EMPTY])),6,5,4,3,13,12,14;
        ~(e = {}) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,10,9,11;
        ~(e = {}) /\
        (int_of_num 1) = int_sub (int_of_num 3) (int_of_num 2) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,4,3,10,9,16;
        !f1 f2.
            f1 face_of p /\
            aff_dim f1 = (int_of_num 2) /\
            f2 face_of p /\
            aff_dim f2 = (int_of_num 2) /\
            ~(f1 = f2) /\
            e SUBSET f1 /\
            e SUBSET f2 /\
            f1 INTER f2 = e /\
            (!f.
                 f face_of p /\
                 aff_dim f = (int_of_num 2) /\
                 e SUBSET f
                 ==> f = f1 \/ f = f2)
            ==> CARD
                {x | x face_of p /\
                     aff_dim x = (int_of_num 2) /\
                     e SUBSET x} =
                2 [18]
        proof
          let f1 f2 be real^3->bool;
          (!f.
               f face_of p /\ aff_dim f = (int_of_num 2) /\ e SUBSET f
               ==> f = f1 \/ f = f2)
          ==> f1 INTER f2 = e
          ==> e SUBSET f2
          ==> e SUBSET f1
          ==> ~(f1 = f2)
          ==> aff_dim f2 = (int_of_num 2)
          ==> f2 face_of p
          ==> aff_dim f1 = (int_of_num 2)
          ==> f1 face_of p
          ==> CARD
              {x | x face_of p /\
                   aff_dim x = (int_of_num 2) /\
                   e SUBSET x} =
              2 [19]
          proof
            assume !f.
                       f face_of p /\
                       aff_dim f = (int_of_num 2) /\
                       e SUBSET f
                       ==> f = f1 \/ f = f2 [20];
            assume f1 INTER f2 = e [21];
            assume e SUBSET f2 [22];
            assume e SUBSET f1 [23];
            assume ~(f1 = f2) [24];
            assume aff_dim f2 = (int_of_num 2) [25];
            assume f2 face_of p [26];
            assume aff_dim f1 = (int_of_num 2) [27];
            assume f1 face_of p [28];
            !x.
                (x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x) =
                (x = f1 \/ x = f2) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20;
            !x.
                (x IN
                 {x | x face_of p /\
                      aff_dim x = (int_of_num 2) /\
                      e SUBSET x}) =
                (x IN {f1, f2}) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,29;
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            {f1, f2} [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,30;
            CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            CARD {f1, f2} [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,31;
            CARD {f1, f2} = 2 [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_CLAUSES; IN_INSERT; FINITE_RULES; NOT_IN_EMPTY; ARITH]),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20;
            CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            CARD {f1, f2} /\
            CARD {f1, f2} = 2 [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,32,33;
            ?y.
                CARD
                {x | x face_of p /\
                     aff_dim x = (int_of_num 2) /\
                     e SUBSET x} =
                y /\
                y = 2 [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {f1:real^3->bool,f2}")),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,3,10,9,28,27,26,25,24,23,22,21,20,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,10,9,19;
        (?f1 f2.
             f1 face_of p /\
             aff_dim f1 = (int_of_num 2) /\
             f2 face_of p /\
             aff_dim f2 = (int_of_num 2) /\
             ~(f1 = f2) /\
             e SUBSET f1 /\
             e SUBSET f2 /\
             f1 INTER f2 = e /\
             (!f.
                  f face_of p /\
                  aff_dim f = (int_of_num 2) /\
                  e SUBSET f
                  ==> f = f1 \/ f = f2))
        ==> CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            2 [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,5,4,3,10,9,18;
        (?f1 f2.
             f1 face_of p /\
             aff_dim f1 =
             int_sub (int_of_num 3)
             (int_sub (int_of_num 3) (int_of_num 2)) /\
             f2 face_of p /\
             aff_dim f2 =
             int_sub (int_of_num 3)
             (int_sub (int_of_num 3) (int_of_num 2)) /\
             ~(f1 = f2) /\
             e SUBSET f1 /\
             e SUBSET f2 /\
             f1 INTER f2 = e /\
             (!f.
                  f face_of p /\
                  aff_dim f =
                  int_sub (int_of_num 3)
                  (int_sub (int_of_num 3) (int_of_num 2)) /\
                  e SUBSET f
                  ==> f = f1 \/ f = f2))
        ==> CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            2 [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,4,3,10,9,36;
        (~(e = {}) /\
         (int_of_num 1) = int_sub (int_of_num 3) (int_of_num 2)
         ==> (?f1 f2.
                  f1 face_of p /\
                  aff_dim f1 =
                  int_sub (int_of_num 3)
                  (int_sub (int_of_num 3) (int_of_num 2)) /\
                  f2 face_of p /\
                  aff_dim f2 =
                  int_sub (int_of_num 3)
                  (int_sub (int_of_num 3) (int_of_num 2)) /\
                  ~(f1 = f2) /\
                  e SUBSET f1 /\
                  e SUBSET f2 /\
                  f1 INTER f2 = e /\
                  (!f.
                       f face_of p /\
                       aff_dim f =
                       int_sub (int_of_num 3)
                       (int_sub (int_of_num 3) (int_of_num 2)) /\
                       e SUBSET f
                       ==> f = f1 \/ f = f2)))
        ==> CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            2 [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,10,9,17,37;
        (polyhedron p /\
         e face_of p /\
         ~(e = {}) /\
         aff_dim e = int_sub (aff_dim p) (int_of_num 2)
         ==> (?f1 f2.
                  f1 face_of p /\
                  aff_dim f1 = int_sub (aff_dim p) (int_of_num 1) /\
                  f2 face_of p /\
                  aff_dim f2 = int_sub (aff_dim p) (int_of_num 1) /\
                  ~(f1 = f2) /\
                  e SUBSET f1 /\
                  e SUBSET f2 /\
                  f1 INTER f2 = e /\
                  (!f.
                       f face_of p /\
                       aff_dim f = int_sub (aff_dim p) (int_of_num 1) /\
                       e SUBSET f
                       ==> f = f1 \/ f = f2)))
        ==> CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 2) /\
                 e SUBSET x} =
            2 [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [POLYTOPE_IMP_POLYHEDRON]),6,5,4,3,10,9,38;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:real^3->bool"; parse_term "e:real^3->bool"]
     POLYHEDRON_RIDGE_TWO_FACETS)),6,5,4,3,10,9,39;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
    !y.
    y face_of p /\ aff_dim y = (int_of_num 1)
    ==> CARD {x | x face_of p /\ aff_dim x = (int_of_num 2) /\ y SUBSET x} =
    2 [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real^3->bool")),6,5,4,3,7;
    (!x.
    x IN {f | f IN {f | f face_of p} /\ aff_dim f = (int_of_num 2)}
    ==> CARD
    {y | y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
        y SUBSET x} =
    m) /\
    (!y.
    y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN {f | f IN {f | f face_of p} /\ aff_dim f = (int_of_num 2)} /\
        y SUBSET x} =
    2) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; GSYM CONJ_ASSOC]),6,5,4,3,40;
    FINITE {f | f IN {f | f face_of p} /\ aff_dim f = (int_of_num 2)} /\
    FINITE {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {f | f IN {f | f face_of p} /\ aff_dim f = (int_of_num 2)}
    ==> CARD
    {y | y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
        (\e. e SUBSET x) y} =
    m) /\
    (!y.
    y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN {f | f IN {f | f face_of p} /\ aff_dim f = (int_of_num 2)} /\
        (\e. e SUBSET x) y} =
    2) [42]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_POLYTOPE_FACES; FINITE_RESTRICT])),6,5,4,3,41;
    FINITE {f | f face_of p /\ aff_dim f = (int_of_num 2)} /\
    FINITE {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {f | f face_of p /\ aff_dim f = (int_of_num 2)}
    ==> CARD
    {y | y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
        (\f e. e SUBSET f) x y} =
    m) /\
    (!y.
    y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN {f | f face_of p /\ aff_dim f = (int_of_num 2)} /\
        (\f e. e SUBSET f) x y} =
    2) [43]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "f face_of s <=> f IN {f | f face_of s}")])),6,5,4,3,42;
    ?R.
    FINITE {f | f face_of p /\ aff_dim f = (int_of_num 2)} /\
    FINITE {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {f | f face_of p /\ aff_dim f = (int_of_num 2)}
    ==> CARD
       {y | y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
            R x y} =
       m) /\
    (!y.
    y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> CARD
       {x | x IN {f | f face_of p /\ aff_dim f = (int_of_num 2)} /\
            R x y} =
       2) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(f:real^3->bool) (e:real^3->bool). e SUBSET f")),6,5,4,3,43;
    m * CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MULTIPLE_COUNTING_LEMMA),6,5,4,3,44;
    !e.
    e face_of p /\ aff_dim e = (int_of_num 1)
    ==> CARD {x | x face_of p /\ aff_dim x = (int_of_num 0) /\ x SUBSET e} =
    2 [46]
    proof
      let e be real^3->bool;
      aff_dim e = (int_of_num 1)
      ==> e face_of p
      ==> CARD
          {x | x face_of p /\ aff_dim x = (int_of_num 0) /\ x SUBSET e} =
          2 [47]
      proof
        assume aff_dim e = (int_of_num 1) [48];
        assume e face_of p [49];
        (aff_dim :(real^3->bool)->int) {} = (int_of_num 1)
        ==> {} face_of p
        ==> F [50]
        proof
          assume (aff_dim :(real^3->bool)->int) {} = (int_of_num 1) [51];
          assume {} face_of p [52];
          int_neg (int_of_num 1) = (int_of_num 1) ==> F [53]
          proof
            assume int_neg (int_of_num 1) = (int_of_num 1) [54];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,3,52,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [AFF_DIM_EMPTY])),6,5,4,3,52,51,53;
        ~(e = {}) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,49,48,50;
        convex p /\ compact p /\ e face_of p [56]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [POLYTOPE_IMP_CONVEX; POLYTOPE_IMP_COMPACT]),6,5,4,3,49,48;
        ?s. convex s /\ compact s /\ e face_of s [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:real^3->bool")),6,5,4,3,49,48,56;
        compact e [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACE_OF_IMP_COMPACT),6,5,4,3,49,48,57;
        convex e [59]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_IMP_CONVEX]),6,5,4,3,49,48;
        !b.
            affine hull b = affine hull e /\
            ~affine_dependent b /\
            aff_dim e = int_sub (int_of_num (CARD b)) (int_of_num 1)
            ==> collinear e [60]
        proof
          let b be real^3->bool;
          affine hull e = affine hull b
          ==> ~affine_dependent b /\
              (int_of_num (CARD b)) = (int_of_num 2)
          ==> collinear e [61]
          proof
            assume affine hull e = affine hull b [62];
            FINITE b
            ==> ~affine_dependent b /\
                (int_of_num (CARD b)) = (int_of_num 2)
            ==> collinear e [63]
            proof
              assume FINITE b [64];
              CARD b = 2 ==> ~affine_dependent b ==> collinear e [65]
              proof
                assume CARD b = 2 [66];
                assume ~affine_dependent b [67];
                b HAS_SIZE 2 [68]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE]),6,5,4,3,49,48,62,64,67,66;
                !a a'.
                    ~(a = a') /\ b = {a, a'}
                    ==> e SUBSET affine hull {a, a'} [69]
                proof
                  let a a' be real^3;
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HULL_SUBSET]),6,5,4,3,49,48,62,64,67,66;
                (?a a'. ~(a = a') /\ b = {a, a'})
                ==> (?u v. e SUBSET affine hull {u, v}) [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),6,5,4,3,49,48,62,64,67,66,69;
                (?a a'. ~(a = a') /\ b = {a, a'}) ==> collinear e [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_AFFINE_HULL]),6,5,4,3,49,48,62,64,67,66,70;
                b HAS_SIZE 2 ==> collinear e [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),6,5,4,3,49,48,62,64,67,66,71;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(b:real^3->bool) HAS_SIZE 2") MP_TAC),6,5,4,3,49,48,62,64,67,66,68,72;
              ~affine_dependent b /\ CARD b = 2 ==> collinear e [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,49,48,62,64,65;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_EQ]),6,5,4,3,49,48,62,64,73;
            ~FINITE b
            ==> ~affine_dependent b /\
                (int_of_num (CARD b)) = (int_of_num 2)
            ==> collinear e [74]
            proof
              assume ~FINITE b [75];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [AFFINE_INDEPENDENT_IMP_FINITE]),6,5,4,3,49,48,62,75;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE(b:real^3->bool)")),6,5,4,3,49,48,62,63,74;
          affine hull b = affine hull e /\
          ~affine_dependent b /\
          (int_of_num (CARD b)) = (int_of_num 2)
          ==> collinear e [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) MP_TAC)),6,5,4,3,49,48,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ARITH (parse_term "&1:int = b - &1 <=> b = &2")]),6,5,4,3,49,48,76;
        (?b.
             affine hull b = affine hull e /\
             ~affine_dependent b /\
             aff_dim e = int_sub (int_of_num (CARD b)) (int_of_num 1))
        ==> collinear e [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:real^3->bool") MP_TAC)),6,5,4,3,49,48,60;
        collinear e [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "e:real^3->bool") AFF_DIM)),6,5,4,3,49,48,77;
        ~(e = {}) /\ compact e /\ convex e /\ collinear e [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),6,5,4,3,49,48,55,58,59,78;
        (?a b. e = closed_segment [a,b]) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_CONVEX_COLLINEAR_SEGMENT),6,5,4,3,49,48,79;
        !a b.
            e = closed_segment [a,b]
            ==> CARD
                {x | x face_of p /\
                     aff_dim x = (int_of_num 0) /\
                     x SUBSET e} =
                2 [81]
        proof
          let a b be real^3;
          assume (e = closed_segment [a,b]) [82];
          a = b
          ==> CARD
              {x | x face_of p /\
                   aff_dim x = (int_of_num 0) /\
                   x SUBSET e} =
              2 [83]
          proof
            assume a = b [84];
            aff_dim e = (int_of_num 1)
            ==> CARD
                {x | x face_of p /\
                     aff_dim x = (int_of_num 0) /\
                     x SUBSET e} =
                2 [85]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SEGMENT_REFL; AFF_DIM_SING; INT_OF_NUM_EQ; ARITH_EQ]),6,5,4,3,49,82,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "aff_dim(e:real^3->bool) = &1")),6,5,4,3,49,48,82,84,85;
          ~(a = b)
          ==> CARD
              {x | x face_of p /\
                   aff_dim x = (int_of_num 0) /\
                   x SUBSET e} =
              2 [86]
          proof
            assume ~(a = b) [87];
            FINITE {a, b} [88]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY]),6,5,4,3,49,48,82,87;
            FINITE {v' | v' = a \/ v' = b} [89]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x = a \\/ x = b} = {a,b}")]),6,5,4,3,49,48,82,87,88;
            FINITE {v' | v' extreme_point_of closed_segment [a,b]} [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXTREME_POINT_OF_SEGMENT]),6,5,4,3,49,48,82,87,89;
            !v.
                v extreme_point_of closed_segment [a,b]
                ==> v extreme_point_of p /\ {v} SUBSET e [91]
            proof
              let v be real^3;
              {v} face_of closed_segment [a,b]
              ==> {v} face_of p /\ {v} SUBSET e [92]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_TRANS; FACE_OF_IMP_SUBSET]),6,5,4,3,49,48,82,87;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FACE_OF_SING]),6,5,4,3,49,48,82,87,92;
            !x.
                x extreme_point_of closed_segment [a,b]
                ==> x extreme_point_of p /\ {x} SUBSET e [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:real^3")),6,5,4,3,49,48,82,87,91;
            !s.
                s face_of p /\ aff_dim s = (int_of_num 0) /\ s SUBSET e
                ==> (?!x.
                         x extreme_point_of closed_segment [a,b] /\
                         {x} = s) [94]
            proof
              let s be real^3->bool;
              s face_of p
              ==> (?a. s = {a}) /\ s SUBSET e
              ==> (?!x.
                       x extreme_point_of closed_segment [a,b] /\
                       {x} = s) [95]
              proof
                assume s face_of p [96];
                s SUBSET e
                ==> (?a. s = {a})
                ==> (?!x.
                         x extreme_point_of closed_segment [a,b] /\
                         {x} = s) [97]
                proof
                  assume s SUBSET e [98];
                  !v.
                      {v} SUBSET e
                      ==> {v} face_of p
                      ==> (?!x.
                               x extreme_point_of closed_segment [a,b] /\
                               {x} = {v}) [99]
                  proof
                    let v be real^3;
                    assume {v} SUBSET e [100];
                    assume {v} face_of p [101];
                    ({v} face_of closed_segment [a,b]) [102]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_FACE]),6,5,4,3,49,48,82,87,101,100;
                    !y.
                        {y} face_of closed_segment [a,b] /\ {y} = {v}
                        ==> y = v [103]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,3,49,48,82,87,101,100;
                    {v} face_of closed_segment [a,b] /\
                    (!y.
                         {y} face_of closed_segment [a,b] /\ {y} = {v}
                         ==> y = v) [104]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,49,48,82,87,101,100,102,103;
                    (v extreme_point_of closed_segment [a,b] /\
                     {v} = {v}) /\
                    (!y.
                         y extreme_point_of closed_segment [a,b] /\
                         {y} = {v}
                         ==> y = v) [105]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM FACE_OF_SING]),6,5,4,3,49,48,82,87,101,100,104;
                    ?x.
                        (x extreme_point_of closed_segment [a,b] /\
                         {x} = {v}) /\
                        (!y.
                             y extreme_point_of closed_segment [a,b] /\
                             {y} = {v}
                             ==> y = x) [106]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:real^3")),6,5,4,3,49,48,82,87,101,100,105;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),6,5,4,3,49,48,82,87,101,100,106;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:real^3") SUBST_ALL_TAC)),6,5,4,3,49,48,82,87,96,98,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),6,5,4,3,49,48,82,87,96,97;
              s face_of p /\ (?a. s = {a}) /\ s SUBSET e
              ==> (?!x.
                       x extreme_point_of closed_segment [a,b] /\
                       {x} = s) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,3,49,48,82,87,95;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AFF_DIM_EQ_0]),6,5,4,3,49,48,82,87,107;
            !y.
                y face_of p /\ aff_dim y = (int_of_num 0) /\ y SUBSET e
                ==> (?!x.
                         x extreme_point_of closed_segment [a,b] /\
                         {x} = y) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:real^3->bool")),6,5,4,3,49,48,82,87,94;
            FINITE {v' | v' extreme_point_of closed_segment [a,b]} /\
            (!x.
                 x extreme_point_of closed_segment [a,b]
                 ==> x extreme_point_of p /\ {x} SUBSET e) /\
            (!y.
                 y face_of p /\
                 aff_dim y = (int_of_num 0) /\
                 y SUBSET e
                 ==> (?!x.
                          x extreme_point_of closed_segment [a,b] /\
                          {x} = y)) [109]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,3,49,48,82,87,90,93,108;
            FINITE {v' | v' extreme_point_of closed_segment [a,b]} /\
            (!x.
                 x IN {v' | v' extreme_point_of closed_segment [a,b]}
                 ==> (\v. {v}) x IN
                     {x | x face_of p /\
                          aff_dim x = (int_of_num 0) /\
                          x SUBSET e}) /\
            (!y.
                 y IN
                 {x | x face_of p /\
                      aff_dim x = (int_of_num 0) /\
                      x SUBSET e}
                 ==> (?!x.
                          x IN
                          {v' | v' extreme_point_of
                                closed_segment [a,b]} /\
                          (\v. {v}) x = y)) [110]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; FACE_OF_SING; AFF_DIM_SING])),6,5,4,3,49,48,82,87,109;
            ?f.
                FINITE {v' | v' extreme_point_of closed_segment [a,b]} /\
                (!x.
                     x IN
                     {v' | v' extreme_point_of closed_segment [a,b]}
                     ==> f x IN
                         {x | x face_of p /\
                              aff_dim x = (int_of_num 0) /\
                              x SUBSET e}) /\
                (!y.
                     y IN
                     {x | x face_of p /\
                          aff_dim x = (int_of_num 0) /\
                          x SUBSET e}
                     ==> (?!x.
                              x IN
                              {v' | v' extreme_point_of
                                    closed_segment [a,b]} /\
                              f x = y)) [111]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\v:real^3. {v}")),6,5,4,3,49,48,82,87,110;
            CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 0) /\
                 x SUBSET e} =
            CARD {v' | v' extreme_point_of closed_segment [a,b]} [112]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ_EQ),6,5,4,3,49,48,82,87,111;
            (if a IN {b}
             then if b IN {} then 0 else SUC 0
             else SUC (if b IN {} then 0 else SUC 0)) =
            2 [113]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_SING; NOT_IN_EMPTY; ARITH]),6,5,4,3,49,48,82,87;
            CARD {a, b} = 2 [114]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_INSERT; CARD_CLAUSES; FINITE_EMPTY]),6,5,4,3,49,48,82,87,113;
            CARD {v' | v' = a \/ v' = b} = 2 [115]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x = a \\/ x = b} = {a,b}")]),6,5,4,3,49,48,82,87,114;
            CARD {v' | v' extreme_point_of closed_segment [a,b]} = 2 [116]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXTREME_POINT_OF_SEGMENT]),6,5,4,3,49,48,82,87,115;
            CARD
            {x | x face_of p /\
                 aff_dim x = (int_of_num 0) /\
                 x SUBSET e} =
            CARD {v' | v' extreme_point_of closed_segment [a,b]} /\
            CARD {v' | v' extreme_point_of closed_segment [a,b]} = 2 [117]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,49,48,82,87,112,116;
            ?y.
                CARD
                {x | x face_of p /\
                     aff_dim x = (int_of_num 0) /\
                     x SUBSET e} =
                y /\
                y = 2 [118]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {v:real^3 | v extreme_point_of segment[a,b]}")),6,5,4,3,49,48,82,87,117;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,3,49,48,82,87,118;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:real^3 = b")),6,5,4,3,49,48,82,83,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a b:real^3. e = segment[a,b]") STRIP_ASSUME_TAC),6,5,4,3,49,48,80,81;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,47;
    !y.
    y face_of p /\ aff_dim y = (int_of_num 1)
    ==> CARD {x | x face_of p /\ aff_dim x = (int_of_num 0) /\ x SUBSET y} =
    2 [119]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real^3->bool")),6,5,4,3,46;
    (!x.
    x IN {v' | v' IN {f | f face_of p} /\ aff_dim v' = (int_of_num 0)}
    ==> CARD
    {y | y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
        x SUBSET y} =
    n) /\
    (!y.
    y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN
        {v' | v' IN {f | f face_of p} /\ aff_dim v' = (int_of_num 0)} /\
        x SUBSET y} =
    2) [120]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; GSYM CONJ_ASSOC]),6,5,4,3,119;
    FINITE {v' | v' IN {f | f face_of p} /\ aff_dim v' = (int_of_num 0)} /\
    FINITE {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {v' | v' IN {f | f face_of p} /\ aff_dim v' = (int_of_num 0)}
    ==> CARD
    {y | y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)} /\
        (\e. x SUBSET e) y} =
    n) /\
    (!y.
    y IN {e | e IN {f | f face_of p} /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN
        {v' | v' IN {f | f face_of p} /\ aff_dim v' = (int_of_num 0)} /\
        (\e. x SUBSET e) y} =
    2) [121]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_POLYTOPE_FACES; FINITE_RESTRICT])),6,5,4,3,120;
    FINITE {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} /\
    FINITE {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)}
    ==> CARD
    {y | y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
        (\v e. v SUBSET e) x y} =
    n) /\
    (!y.
    y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> CARD
    {x | x IN {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} /\
        (\v e. v SUBSET e) x y} =
    2) [122]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "f face_of s <=> f IN {f | f face_of s}")])),6,5,4,3,121;
    ?R.
    FINITE {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} /\
    FINITE {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    (!x.
    x IN {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)}
    ==> CARD
       {y | y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
            R x y} =
       n) /\
    (!y.
    y IN {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> CARD
       {x | x IN {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} /\
            R x y} =
       2) [123]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(v:real^3->bool) (e:real^3->bool). v SUBSET e")),6,5,4,3,122;
    n * CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} [124]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MULTIPLE_COUNTING_LEMMA),6,5,4,3,123;
    m * CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    n * CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} [125]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,45,124;
    n * CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> m * CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> (CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
    CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}) -
    CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
    2
    ==> m = 3 /\ n = 3 \/
    m = 4 /\ n = 3 \/
    m = 3 /\ n = 4 \/
    m = 5 /\ n = 3 \/
    m = 3 /\ n = 5 [126]
    proof
      assume n *
             CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} =
             2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} [127];
      assume m * CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
             2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} [128];
      CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
      CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
      CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} + 2
      ==> m = 3 /\ n = 3 \/
          m = 4 /\ n = 3 \/
          m = 3 /\ n = 4 \/
          m = 5 /\ n = 3 \/
          m = 3 /\ n = 5 [129]
      proof
        assume CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
               CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
               CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} + 2 [130];
        int_le (int_of_num 4)
        (int_of_num (CARD {v' | v' extreme_point_of p}))
        ==> 4 <= CARD {v' | v' extreme_point_of p} [131]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INT_OF_NUM_LE]),6,5,4,3,128,127,130;
        int_le (int_add (int_of_num 3) (int_of_num 1))
        (int_of_num (CARD {v' | v' extreme_point_of p}))
        ==> 4 <= CARD {v' | v' extreme_point_of p} [132]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,4,3,128,127,130,131;
        (polytope p
         ==> int_le (int_add (aff_dim p) (int_of_num 1))
             (int_of_num (CARD {v' | v' extreme_point_of p})))
        ==> 4 <= CARD {v' | v' extreme_point_of p} [133]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,132;
        4 <= CARD {v' | v' extreme_point_of p} [134]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:real^3->bool") POLYTOPE_VERTEX_LOWER_BOUND)),6,5,4,3,128,127,130,133;
        4 <= CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} [135]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIZE_ZERO_DIMENSIONAL_FACES; POLYTOPE_IMP_POLYHEDRON]),6,5,4,3,128,127,130,134;
        4 <= CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)}
        ==> m = 3 /\ n = 3 \/
            m = 4 /\ n = 3 \/
            m = 3 /\ n = 4 \/
            m = 5 /\ n = 3 \/
            m = 3 /\ n = 5 [136]
        proof
          assume 4 <=
                 CARD
                 {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} [137];
          !x.
              (x face_of p /\ ~(x = {}) /\ aff_dim x = (int_of_num 2)) =
              (x face_of p /\ aff_dim x = (int_of_num 2)) [138]
          proof
            let x be real^3->bool;
            aff_dim x = (int_of_num 2)
            ==> ~(x = {})
            ==> x face_of p
            ==> x face_of p /\ aff_dim x = (int_of_num 2) [139]
            proof
              assume aff_dim x = (int_of_num 2) [140];
              assume ~(x = {}) [141];
              assume x face_of p [142];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,137,142,141,140;
            x face_of p /\ ~(x = {}) /\ aff_dim x = (int_of_num 2)
            ==> x face_of p /\ aff_dim x = (int_of_num 2) [143]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,128,127,130,137,139;
            aff_dim x = (int_of_num 2)
            ==> x face_of p
            ==> x face_of p /\ ~(x = {}) /\ aff_dim x = (int_of_num 2) [144]
            proof
              assume aff_dim x = (int_of_num 2) [145];
              assume x face_of p [146];
              ~(x = {}) [147]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_ARITH (parse_term "~(&2:int = -- &1)"); AFF_DIM_EMPTY]),6,5,4,3,128,127,130,137,146,145;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,137,146,145,147;
            x face_of p /\ aff_dim x = (int_of_num 2)
            ==> x face_of p /\ ~(x = {}) /\ aff_dim x = (int_of_num 2) [148]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,128,127,130,137,144;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),6,5,4,3,128,127,130,137,143,148;
          !x.
              (x face_of p /\
               ~(x = {}) /\
               aff_dim x = int_sub (int_of_num 3) (int_of_num 1)) =
              (x face_of p /\ aff_dim x = (int_of_num 2)) [149]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,4,3,128,127,130,137,138;
          !x.
              (x IN
               {f | f face_of p /\
                    ~(f = {}) /\
                    aff_dim f = int_sub (int_of_num 3) (int_of_num 1)}) =
              (x IN {f | f face_of p /\ aff_dim f = (int_of_num 2)}) [150]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,128,127,130,137,149;
          {f | f face_of p /\
               ~(f = {}) /\
               aff_dim f = int_sub (int_of_num 3) (int_of_num 1)} =
          {f | f face_of p /\ aff_dim f = (int_of_num 2)} [151]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),6,5,4,3,128,127,130,137,150;
          CARD
          {f | f face_of p /\
               ~(f = {}) /\
               aff_dim f = int_sub (int_of_num 3) (int_of_num 1)} =
          CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [152]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,128,127,130,137,151;
          (4 <=
           CARD
           {f | f face_of p /\
                ~(f = {}) /\
                aff_dim f = int_sub (int_of_num 3) (int_of_num 1)}) =
          (4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}) [153]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,128,127,130,137,152;
          4 <=
          CARD
          {f | f face_of p /\
               ~(f = {}) /\
               aff_dim f = int_sub (int_of_num 3) (int_of_num 1)}
          ==> 4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [154]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,4,3,128,127,130,137,153;
          int_le (int_of_num 4) (int_of_num (CARD {f | f facet_of p}))
          ==> 4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [155]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_OF_NUM_LE; facet_of]),6,5,4,3,128,127,130,137,154;
          (~((int_of_num 3) = (int_of_num 0))
           ==> int_le (int_add (int_of_num 3) (int_of_num 1))
               (int_of_num (CARD {f | f facet_of p})))
          ==> 4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [156]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,4,3,128,127,130,137,155;
          (polytope p /\ ~(aff_dim p = (int_of_num 0))
           ==> int_le (int_add (aff_dim p) (int_of_num 1))
               (int_of_num (CARD {f | f facet_of p})))
          ==> 4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,137,156;
          4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [158]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:real^3->bool") POLYTOPE_FACET_LOWER_BOUND)),6,5,4,3,128,127,130,137,157;
          4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}
          ==> m = 3 /\ n = 3 \/
              m = 4 /\ n = 3 \/
              m = 3 /\ n = 4 \/
              m = 5 /\ n = 3 \/
              m = 3 /\ n = 5 [159]
          proof
            assume 4 <=
                   CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} [160];
            CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} = 0
            ==> 6 <=
                CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
            ==> m = 3 /\ n = 3 \/
                m = 4 /\ n = 3 \/
                m = 3 /\ n = 4 \/
                m = 5 /\ n = 3 \/
                m = 3 /\ n = 5 [161]
            proof
              assume CARD
                     {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
                     0 [162];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),6,5,4,3,128,127,130,137,160,162;
            ~(CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} = 0)
            ==> 6 <=
                CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
            ==> m = 3 /\ n = 3 \/
                m = 4 /\ n = 3 \/
                m = 3 /\ n = 4 \/
                m = 5 /\ n = 3 \/
                m = 3 /\ n = 5 [163]
            proof
              assume ~(CARD
                       {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
                       0) [164];
              6 <= CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
              ==> m = 3 /\ n = 3 \/
                  m = 4 /\ n = 3 \/
                  m = 3 /\ n = 4 \/
                  m = 5 /\ n = 3 \/
                  m = 3 /\ n = 5 [165]
              proof
                assume 6 <=
                       CARD
                       {e | e face_of p /\ aff_dim e = (int_of_num 1)} [166];
                {f | f face_of p /\ aff_dim f = (int_of_num 2)} = {}
                ==> 3 <= m [167]
                proof
                  assume {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
                         {} [168];
                  4 <= 0 ==> 3 <= m [169]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,128,127,130,137,164,166,168;
                  4 <=
                  CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}
                  ==> 3 <= m [170]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CARD_CLAUSES]),6,5,4,3,128,127,130,137,164,166,168,169;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "4 <= CARD {f:real^3->bool | f face_of p /\\ aff_dim f = &2}")),6,5,4,3,128,127,130,137,160,164,166,168,170;
                ~({f | f face_of p /\ aff_dim f = (int_of_num 2)} = {})
                ==> 3 <= m [171]
                proof
                  assume ~({f | f face_of p /\
                                aff_dim f = (int_of_num 2)} =
                           {}) [172];
                  !f.
                      f face_of p /\ aff_dim f = (int_of_num 2)
                      ==> 3 <= m [173]
                  proof
                    let f be real^3->bool;
                    aff_dim f = (int_of_num 2)
                    ==> f face_of p
                    ==> 3 <=
                        CARD
                        {e | e face_of p /\
                             aff_dim e = (int_of_num 1) /\
                             e SUBSET f} [174]
                    proof
                      assume aff_dim f = (int_of_num 2) [175];
                      assume f face_of p [176];
                      polytope f [177]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_POLYTOPE_POLYTOPE]),6,5,3,128,127,130,137,160,164,166,176,175;
                      !e.
                          (e face_of f /\
                           ~(e = {}) /\
                           aff_dim e = (int_of_num 1)) =
                          (e face_of p /\
                           aff_dim e = (int_of_num 1) /\
                           e SUBSET f) [178]
                      proof
                        let e be real^3->bool;
                        e = {}
                        ==> e face_of f /\
                            ~(e = {}) /\
                            aff_dim e = (int_of_num 1)
                        ==> e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f [179]
                        proof
                          assume e = {} [180];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [AFF_DIM_EMPTY]),6,5,3,128,127,130,137,160,164,166,176,175,180;
                        ~(e = {})
                        ==> e face_of f /\
                            ~(e = {}) /\
                            aff_dim e = (int_of_num 1)
                        ==> e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f [181]
                        proof
                          assume ~(e = {}) [182];
                          e face_of f /\ aff_dim e = (int_of_num 1)
                          ==> e face_of p /\ e SUBSET f [183]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_TRANS; FACE_OF_IMP_SUBSET]),6,5,3,128,127,130,137,160,164,166,176,175,182;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFF_DIM_EMPTY]),6,5,3,128,127,130,137,160,164,166,176,175,182,183;
                        e face_of f /\
                        ~(e = {}) /\
                        aff_dim e = (int_of_num 1)
                        ==> e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f [184]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "e:real^3->bool = {}")),6,5,3,128,127,130,137,160,164,166,176,175,179,181;
                        e = {}
                        ==> e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f
                        ==> e face_of f /\
                            ~(e = {}) /\
                            aff_dim e = (int_of_num 1) [185]
                        proof
                          assume e = {} [186];
                          ~({} face_of p /\
                            int_neg (int_of_num 1) = (int_of_num 1) /\
                            {} SUBSET f) [187]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_REDUCE_CONV),6,5,3,128,127,130,137,160,164,166,176,175,186;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFF_DIM_EMPTY]),6,5,3,128,127,130,137,160,164,166,176,175,186,187;
                        ~(e = {})
                        ==> e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f
                        ==> e face_of f /\
                            ~(e = {}) /\
                            aff_dim e = (int_of_num 1) [188]
                        proof
                          assume ~(e = {}) [189];
                          e face_of p /\
                          aff_dim e = (int_of_num 1) /\
                          e SUBSET f
                          ==> e face_of f [190]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FACE_OF_FACE]),6,5,3,128,127,130,137,160,164,166,176,175,189;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [AFF_DIM_EMPTY]),6,5,3,128,127,130,137,160,164,166,176,175,189,190;
                        e face_of p /\
                        aff_dim e = (int_of_num 1) /\
                        e SUBSET f
                        ==> e face_of f /\
                            ~(e = {}) /\
                            aff_dim e = (int_of_num 1) [191]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "e:real^3->bool = {}")),6,5,3,128,127,130,137,160,164,166,176,175,185,188;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),6,5,3,128,127,130,137,160,164,166,176,175,184,191;
                      !x.
                          (x face_of f /\
                           ~(x = {}) /\
                           aff_dim x = (int_of_num 1)) =
                          (x face_of p /\
                           aff_dim x = (int_of_num 1) /\
                           x SUBSET f) [192]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real^3->bool")),6,5,3,128,127,130,137,160,164,166,176,175,178;
                      !x.
                          (x IN
                           {f' | f' face_of f /\
                                 ~(f' = {}) /\
                                 aff_dim f' = (int_of_num 1)}) =
                          (x IN
                           {e | e face_of p /\
                                aff_dim e = (int_of_num 1) /\
                                e SUBSET f}) [193]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,3,128,127,130,137,160,164,166,176,175,192;
                      {f' | f' face_of f /\
                            ~(f' = {}) /\
                            aff_dim f' = (int_of_num 1)} =
                      {e | e face_of p /\
                           aff_dim e = (int_of_num 1) /\
                           e SUBSET f} [194]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),6,5,3,128,127,130,137,160,164,166,176,175,193;
                      CARD
                      {f' | f' face_of f /\
                            ~(f' = {}) /\
                            aff_dim f' = (int_of_num 1)} =
                      CARD
                      {e | e face_of p /\
                           aff_dim e = (int_of_num 1) /\
                           e SUBSET f} [195]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,3,128,127,130,137,160,164,166,176,175,194;
                      (3 <=
                       CARD
                       {f' | f' face_of f /\
                             ~(f' = {}) /\
                             aff_dim f' = (int_of_num 1)}) =
                      (3 <=
                       CARD
                       {e | e face_of p /\
                            aff_dim e = (int_of_num 1) /\
                            e SUBSET f}) [196]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,3,128,127,130,137,160,164,166,176,175,195;
                      3 <=
                      CARD
                      {f' | f' face_of f /\
                            ~(f' = {}) /\
                            aff_dim f' = (int_of_num 1)}
                      ==> 3 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1) /\
                               e SUBSET f} [197]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,3,128,127,130,137,160,164,166,176,175,196;
                      int_le (int_of_num 3)
                      (int_of_num (CARD
                                   {f' | f' face_of f /\
                                         ~(f' = {}) /\
                                         aff_dim f' = (int_of_num 1)}))
                      ==> 3 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1) /\
                               e SUBSET f} [198]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_LE]),6,5,3,128,127,130,137,160,164,166,176,175,197;
                      (polytope f
                       ==> int_le (int_of_num 3)
                           (int_of_num (CARD
                                        {f' | f' face_of f /\
                                              ~(f' = {}) /\
                                              aff_dim f' =
                                              (int_of_num 1)})))
                      ==> 3 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1) /\
                               e SUBSET f} [199]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,3,128,127,130,137,160,164,166,176,175,177,198;
                      (polytope f /\ ~((int_of_num 2) = (int_of_num 0))
                       ==> int_le
                           (int_add (int_of_num 2) (int_of_num 1))
                           (int_of_num (CARD
                                        {f' | f' face_of f /\
                                              ~(f' = {}) /\
                                              aff_dim f' =
                                              int_sub (int_of_num 2)
                                              (int_of_num 1)})))
                      ==> 3 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1) /\
                               e SUBSET f} [200]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,5,3,128,127,130,137,160,164,166,176,175,199;
                      (polytope f /\ ~(aff_dim f = (int_of_num 0))
                       ==> int_le (int_add (aff_dim f) (int_of_num 1))
                           (int_of_num (CARD {f' | f' facet_of f})))
                      ==> 3 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1) /\
                               e SUBSET f} [201]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [facet_of]),6,5,3,128,127,130,137,160,164,166,176,175,200;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "f:real^3->bool") POLYTOPE_FACET_LOWER_BOUND)),6,5,3,128,127,130,137,160,164,166,176,175,201;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (STRIP_ASSUME_TAC th)
       (FIRST_X_ASSUM ((o) ((o) SUBST1_TAC SYM) (C MATCH_MP th))))),6,5,4,3,128,127,130,137,160,164,166,174;
                  (?x. x face_of p /\ aff_dim x = (int_of_num 2))
                  ==> 3 <= m [202]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:real^3->bool") MP_TAC)),6,5,4,3,128,127,130,137,160,164,166,173;
                  (?x.
                       x IN
                       {f | f face_of p /\ aff_dim f = (int_of_num 2)})
                  ==> 3 <= m [203]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,128,127,130,137,160,164,166,202;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),6,5,4,3,128,127,130,137,160,164,166,172,203;
                3 <= m [204]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "{f:real^3->bool | f face_of p /\\ aff_dim f = &2} = {}")),6,5,4,3,128,127,130,137,160,164,166,167,171;
                3 <= m
                ==> m = 3 /\ n = 3 \/
                    m = 4 /\ n = 3 \/
                    m = 3 /\ n = 4 \/
                    m = 5 /\ n = 3 \/
                    m = 3 /\ n = 5 [205]
                proof
                  assume 3 <= m [206];
                  ~(m = 0)
                  ==> m = 3 /\ n = 3 \/
                      m = 4 /\ n = 3 \/
                      m = 3 /\ n = 4 \/
                      m = 5 /\ n = 3 \/
                      m = 3 /\ n = 5 [207]
                  proof
                    assume ~(m = 0) [208];
                    n = 0
                    ==> m = 3 /\ n = 3 \/
                        m = 4 /\ n = 3 \/
                        m = 3 /\ n = 4 \/
                        m = 5 /\ n = 3 \/
                        m = 3 /\ n = 5 [209]
                    proof
                      assume n = 0 [210];
                      ~(m = 0)
                      ==> 3 <= m
                      ==> 6 <=
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1)}
                      ==> ~(CARD
                            {e | e face_of p /\
                                 aff_dim e = (int_of_num 1)} =
                            0)
                      ==> 4 <=
                          CARD
                          {f | f face_of p /\
                               aff_dim f = (int_of_num 2)}
                      ==> 4 <=
                          CARD
                          {v' | v' face_of p /\
                                aff_dim v' = (int_of_num 0)}
                      ==> CARD
                          {v' | v' face_of p /\
                                aff_dim v' = (int_of_num 0)} +
                          CARD
                          {f | f face_of p /\
                               aff_dim f = (int_of_num 2)} =
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1)} +
                          2
                      ==> 0 *
                          CARD
                          {v' | v' face_of p /\
                                aff_dim v' = (int_of_num 0)} =
                          2 *
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1)}
                      ==> m *
                          CARD
                          {f | f face_of p /\
                               aff_dim f = (int_of_num 2)} =
                          2 *
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1)}
                      ==> (!v.
                               v face_of p /\
                               aff_dim v = (int_of_num 0)
                               ==> CARD
                                   {e | e face_of p /\
                                        aff_dim e = (int_of_num 1) /\
                                        v SUBSET e} =
                                   0)
                      ==> m = 3 /\ 0 = 3 \/
                          m = 4 /\ 0 = 3 \/
                          m = 3 /\ 0 = 4 \/
                          m = 5 /\ 0 = 3 \/
                          m = 3 /\ 0 = 5 [211]
                      proof
                        assume ~(m = 0) [212];
                        assume 3 <= m [213];
                        assume 6 <=
                               CARD
                               {e | e face_of p /\
                                    aff_dim e = (int_of_num 1)} [214];
                        assume ~(CARD
                                 {e | e face_of p /\
                                      aff_dim e = (int_of_num 1)} =
                                 0) [215];
                        assume 4 <=
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} [216];
                        assume 4 <=
                               CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} [217];
                        assume CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} +
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} =
                               CARD
                               {e | e face_of p /\
                                    aff_dim e = (int_of_num 1)} +
                               2 [218];
                        assume 0 *
                               CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} =
                               2 *
                               CARD
                               {e | e face_of p /\
                                    aff_dim e = (int_of_num 1)} [219];
                        assume m *
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} =
                               2 *
                               CARD
                               {e | e face_of p /\
                                    aff_dim e = (int_of_num 1)} [220];
                        assume !v.
                                   v face_of p /\
                                   aff_dim v = (int_of_num 0)
                                   ==> CARD
                                       {e | e face_of p /\
                                            aff_dim e = (int_of_num 1) /\
                                            v SUBSET e} =
                                       0 [221];
                        CARD
                        {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
                        0
                        ==> m = 3 /\ 0 = 3 \/
                            m = 4 /\ 0 = 3 \/
                            m = 3 /\ 0 = 4 \/
                            m = 5 /\ 0 = 3 \/
                            m = 3 /\ 0 = 5 [222]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,221,220,218,217,216,215,214,213,212;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "0 * x = 2 * e ==> e = 0"))))),6,5,4,221,220,219,218,217,216,215,214,213,212,222;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "n = 0") SUBST_ALL_TAC),6,5,4,3,128,127,130,137,160,164,166,206,208,210,211;
                    ~(n = 0)
                    ==> m = 3 /\ n = 3 \/
                        m = 4 /\ n = 3 \/
                        m = 3 /\ n = 4 \/
                        m = 5 /\ n = 3 \/
                        m = 3 /\ n = 5 [223]
                    proof
                      assume ~(n = 0) [224];
                      !E.
                          CARD
                          {e | e face_of p /\
                               aff_dim e = (int_of_num 1)} =
                          E
                          ==> ~(n = 0)
                          ==> ~(m = 0)
                          ==> 3 <= m
                          ==> 6 <= E
                          ==> ~(E = 0)
                          ==> 4 <=
                              CARD
                              {f | f face_of p /\
                                   aff_dim f = (int_of_num 2)}
                          ==> 4 <=
                              CARD
                              {v' | v' face_of p /\
                                    aff_dim v' = (int_of_num 0)}
                          ==> CARD
                              {v' | v' face_of p /\
                                    aff_dim v' = (int_of_num 0)} +
                              CARD
                              {f | f face_of p /\
                                   aff_dim f = (int_of_num 2)} =
                              E + 2
                          ==> n *
                              CARD
                              {v' | v' face_of p /\
                                    aff_dim v' = (int_of_num 0)} =
                              2 * E
                          ==> m *
                              CARD
                              {f | f face_of p /\
                                   aff_dim f = (int_of_num 2)} =
                              2 * E
                          ==> E * 2 * (m + n) = m * n * (E + 2)
                          ==> m = 3 /\ n = 3 \/
                              m = 4 /\ n = 3 \/
                              m = 3 /\ n = 4 \/
                              m = 5 /\ n = 3 \/
                              m = 3 /\ n = 5 [225]
                      proof
                        let E be num;
                        assume CARD
                               {e | e face_of p /\
                                    aff_dim e = (int_of_num 1)} =
                               E [226];
                        assume ~(n = 0) [227];
                        assume ~(m = 0) [228];
                        assume 3 <= m [229];
                        assume 6 <= E [230];
                        assume ~(E = 0) [231];
                        assume 4 <=
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} [232];
                        assume 4 <=
                               CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} [233];
                        assume CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} +
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} =
                               E + 2 [234];
                        assume n *
                               CARD
                               {v' | v' face_of p /\
                                     aff_dim v' = (int_of_num 0)} =
                               2 * E [235];
                        assume m *
                               CARD
                               {f | f face_of p /\
                                    aff_dim f = (int_of_num 2)} =
                               2 * E [236];
                        n = 1
                        ==> E * 2 * (m + n) = m * n * (E + 2)
                        ==> m = 3 /\ n = 3 \/
                            m = 4 /\ n = 3 \/
                            m = 3 /\ n = 4 \/
                            m = 5 /\ n = 3 \/
                            m = 3 /\ n = 5 [237]
                        proof
                          assume n = 1 [238];
                          2 * m < 2 * (m + 2) [239]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238;
                          2 <= E /\ m + 2 <= m + 2 [240]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238;
                          2 * (m + 2) <= E * (m + 2) [241]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,240;
                          2 * m < 2 * (m + 2) /\
                          2 * (m + 2) <= E * (m + 2) [242]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,239,241;
                          ?n. 2 * m < n /\ n <= E * (m + 2) [243]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 * (m + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,242;
                          2 * m < E * (m + 2) [244]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,243;
                          ~(E * (m + 2) = 2 * m) [245]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "n:num < m ==> ~(m = n)"))),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,244;
                          E * (m + 2) = 2 * m
                          ==> m = 3 /\ 1 = 3 \/
                              m = 4 /\ 1 = 3 \/
                              m = 3 /\ 1 = 4 \/
                              m = 5 /\ 1 = 3 \/
                              m = 3 /\ 1 = 5 [246]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,245;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_CLAUSES;
  ARITH_RULE
    (parse_term "E * 2 * (n + 1) = n * (E + 2) <=> E * (n + 2) = 2 * n")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,238,246;
                        ~(n = 1)
                        ==> E * 2 * (m + n) = m * n * (E + 2)
                        ==> m = 3 /\ n = 3 \/
                            m = 4 /\ n = 3 \/
                            m = 3 /\ n = 4 \/
                            m = 5 /\ n = 3 \/
                            m = 3 /\ n = 5 [247]
                        proof
                          assume ~(n = 1) [248];
                          n = 2
                          ==> E * 2 * (m + n) = m * n * (E + 2)
                          ==> m = 3 /\ n = 3 \/
                              m = 4 /\ n = 3 \/
                              m = 3 /\ n = 4 \/
                              m = 5 /\ n = 3 \/
                              m = 3 /\ n = 5 [249]
                          proof
                            assume n = 2 [250];
                            n = 2
                            ==> ~(n = 1)
                            ==> CARD
                                {e | e face_of p /\
                                     aff_dim e = (int_of_num 1)} =
                                E
                            ==> ~(n = 0)
                            ==> ~(E = 0)
                            ==> 3 <= E
                            ==> 6 <= E
                            ==> ~(E = 0)
                            ==> 4 <=
                                CARD
                                {f | f face_of p /\
                                     aff_dim f = (int_of_num 2)}
                            ==> 4 <=
                                CARD
                                {v' | v' face_of p /\
                                      aff_dim v' = (int_of_num 0)}
                            ==> CARD
                                {v' | v' face_of p /\
                                      aff_dim v' = (int_of_num 0)} +
                                CARD
                                {f | f face_of p /\
                                     aff_dim f = (int_of_num 2)} =
                                E + 2
                            ==> n *
                                CARD
                                {v' | v' face_of p /\
                                      aff_dim v' = (int_of_num 0)} =
                                2 * E
                            ==> E *
                                CARD
                                {f | f face_of p /\
                                     aff_dim f = (int_of_num 2)} =
                                2 * E
                            ==> (!v.
                                     v face_of p /\
                                     aff_dim v = (int_of_num 0)
                                     ==> CARD
                                         {e | e face_of p /\
                                              aff_dim e =
                                              (int_of_num 1) /\
                                              v SUBSET e} =
                                         n)
                            ==> (!f.
                                     f face_of p /\
                                     aff_dim f = (int_of_num 2)
                                     ==> CARD
                                         {e | e face_of p /\
                                              aff_dim e =
                                              (int_of_num 1) /\
                                              e SUBSET f} =
                                         E)
                            ==> E = 3 /\ 2 = 3 \/
                                E = 4 /\ 2 = 3 \/
                                E = 3 /\ 2 = 4 \/
                                E = 5 /\ 2 = 3 \/
                                E = 3 /\ 2 = 5 [251]
                            proof
                              assume n = 2 [252];
                              assume ~(n = 1) [253];
                              assume CARD
                                     {e | e face_of p /\
                                          aff_dim e = (int_of_num 1)} =
                                     E [254];
                              assume ~(n = 0) [255];
                              assume ~(E = 0) [256];
                              assume 3 <= E [257];
                              assume 6 <= E [258];
                              assume ~(E = 0) [259];
                              assume 4 <=
                                     CARD
                                     {f | f face_of p /\
                                          aff_dim f = (int_of_num 2)} [260];
                              assume 4 <=
                                     CARD
                                     {v' | v' face_of p /\
                                           aff_dim v' = (int_of_num 0)} [261];
                              assume CARD
                                     {v' | v' face_of p /\
                                           aff_dim v' = (int_of_num 0)} +
                                     CARD
                                     {f | f face_of p /\
                                          aff_dim f = (int_of_num 2)} =
                                     E + 2 [262];
                              assume n *
                                     CARD
                                     {v' | v' face_of p /\
                                           aff_dim v' = (int_of_num 0)} =
                                     2 * E [263];
                              assume E *
                                     CARD
                                     {f | f face_of p /\
                                          aff_dim f = (int_of_num 2)} =
                                     2 * E [264];
                              assume !v.
                                         v face_of p /\
                                         aff_dim v = (int_of_num 0)
                                         ==> CARD
                                             {e | e face_of p /\
                                                  aff_dim e =
                                                  (int_of_num 1) /\
                                                  v SUBSET e} =
                                             n [265];
                              assume !f.
                                         f face_of p /\
                                         aff_dim f = (int_of_num 2)
                                         ==> CARD
                                             {e | e face_of p /\
                                                  aff_dim e =
                                                  (int_of_num 1) /\
                                                  e SUBSET f} =
                                             E [266];
                              E = 0 \/
                              CARD
                              {f | f face_of p /\
                                   aff_dim f = (int_of_num 2)} =
                              2
                              ==> E = 3 /\ 2 = 3 \/
                                  E = 4 /\ 2 = 3 \/
                                  E = 3 /\ 2 = 4 \/
                                  E = 5 /\ 2 = 3 \/
                                  E = 3 /\ 2 = 5 [267]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,266,265,263,262,261,260,259,258,257,259,255,254,253,252;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP (NUM_RING (parse_term "E * c = 2 * E ==> E = 0 \\/ c = 2"))))),6,5,266,265,264,263,262,261,260,259,258,257,259,255,254,253,252,267;
                            E = m
                            ==> m = 3 /\ 2 = 3 \/
                                m = 4 /\ 2 = 3 \/
                                m = 3 /\ 2 = 4 \/
                                m = 5 /\ 2 = 3 \/
                                m = 3 /\ 2 = 5 [268]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,250,251;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "E * 2 * (n + 2) = n * 2 * (E + 2) <=>\n                                E = n")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,250,268;
                          ~(n = 2)
                          ==> E * 2 * (m + n) = m * n * (E + 2)
                          ==> m = 3 /\ n = 3 \/
                              m = 4 /\ n = 3 \/
                              m = 3 /\ n = 4 \/
                              m = 5 /\ n = 3 \/
                              m = 3 /\ n = 5 [269]
                          proof
                            assume ~(n = 2) [270];
                            3 <= n [271]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270;
                            3 <= n
                            ==> E * 2 * (m + n) = m * n * (E + 2)
                            ==> m = 3 /\ n = 3 \/
                                m = 4 /\ n = 3 \/
                                m = 3 /\ n = 4 \/
                                m = 5 /\ n = 3 \/
                                m = 3 /\ n = 5 [272]
                            proof
                              assume 3 <= n [273];
                              m * n < 2 * (m + n)
                              ==> E * 2 * (m + n) = m * n * (E + 2)
                              ==> m = 3 /\ n = 3 \/
                                  m = 4 /\ n = 3 \/
                                  m = 3 /\ n = 4 \/
                                  m = 5 /\ n = 3 \/
                                  m = 3 /\ n = 5 [274]
                              proof
                                assume m * n < 2 * (m + n) [275];
                                E * 2 * (m + n) = m * n * (E + 2)
                                ==> m = 3 /\ n = 3 \/
                                    m = 4 /\ n = 3 \/
                                    m = 3 /\ n = 4 \/
                                    m = 5 /\ n = 3 \/
                                    m = 3 /\ n = 5 [276]
                                proof
                                  assume E * 2 * (m + n) =
                                         m * n * (E + 2) [277];
                                  4 + 4 * 2 <= 4 * n [278]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277;
                                  real_le
                                  (real_add (real_of_num 4)
                                  (real_mul (real_of_num 4)
                                  (real_of_num 2)))
                                  (real_mul (real_of_num 4)
                                  (real_of_num n)) [279]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,278;
                                  real_le (real_of_num 4)
                                  (real_mul (real_of_num 4)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))) [280]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LDISTRIB; REAL_SUB_RDISTRIB; REAL_LE_SUB_LADD]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,279;
                                  real_lt
                                  (real_mul (real_of_num m)
                                  (real_of_num n))
                                  (real_mul (real_of_num 2)
                                  (real_add (real_of_num m)
                                  (real_of_num n))) /\
                                  real_le (real_of_num 4)
                                  (real_mul (real_of_num 4)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))) [281]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,280;
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_of_num 4) /\
                                  real_le (real_of_num 4)
                                  (real_mul (real_of_num 4)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))) [282]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(m - &2) * (n - &2) < &4 <=>\n                            m * n < &2 * (m + n)")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,281;
                                  ?y.
                                      real_lt
                                      (real_mul
                                       (real_sub (real_of_num m)
                                       (real_of_num 2))
                                      (real_sub (real_of_num n)
                                      (real_of_num 2)))
                                      y /\
                                      real_le y
                                      (real_mul (real_of_num 4)
                                      (real_sub (real_of_num n)
                                      (real_of_num 2))) [283]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&4")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,282;
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_mul (real_of_num 4)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))) [284]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,283;
                                  real_lt (real_of_num 0)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)) /\
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_mul (real_of_num 4)
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))) [285]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_SUB_LT; REAL_OF_NUM_LT; ARITH_RULE (parse_term "2 < n <=> 3 <= n")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,284;
                                  ?z.
                                      real_lt (real_of_num 0) z /\
                                      real_lt
                                      (real_mul
                                       (real_sub (real_of_num m)
                                       (real_of_num 2))
                                      z)
                                      (real_mul (real_of_num 4) z) [286]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&n - &2")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,285;
                                  real_lt
                                  (real_sub (real_of_num m)
                                  (real_of_num 2))
                                  (real_of_num 4) [287]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,286;
                                  4 + 2 * 4 <= m * 4 [288]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277;
                                  real_le
                                  (real_add (real_of_num 4)
                                  (real_mul (real_of_num 2)
                                  (real_of_num 4)))
                                  (real_mul (real_of_num m)
                                  (real_of_num 4)) [289]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,288;
                                  real_le (real_of_num 4)
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_of_num 4)) [290]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LDISTRIB; REAL_SUB_RDISTRIB; REAL_LE_SUB_LADD]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,289;
                                  real_lt
                                  (real_mul (real_of_num m)
                                  (real_of_num n))
                                  (real_mul (real_of_num 2)
                                  (real_add (real_of_num m)
                                  (real_of_num n))) /\
                                  real_le (real_of_num 4)
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_of_num 4)) [291]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,290;
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_of_num 4) /\
                                  real_le (real_of_num 4)
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_of_num 4)) [292]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(m - &2) * (n - &2) < &4 <=>\n                            m * n < &2 * (m + n)")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,291;
                                  ?y.
                                      real_lt
                                      (real_mul
                                       (real_sub (real_of_num m)
                                       (real_of_num 2))
                                      (real_sub (real_of_num n)
                                      (real_of_num 2)))
                                      y /\
                                      real_le y
                                      (real_mul
                                       (real_sub (real_of_num m)
                                       (real_of_num 2))
                                      (real_of_num 4)) [293]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&4")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,292;
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_of_num 4)) [294]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,293;
                                  real_lt (real_of_num 0)
                                  (real_sub (real_of_num m)
                                  (real_of_num 2)) /\
                                  real_lt
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_sub (real_of_num n)
                                  (real_of_num 2)))
                                  (real_mul
                                   (real_sub (real_of_num m)
                                   (real_of_num 2))
                                  (real_of_num 4)) [295]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_SUB_LT; REAL_OF_NUM_LT; ARITH_RULE (parse_term "2 < n <=> 3 <= n")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,294;
                                  ?x.
                                      real_lt (real_of_num 0) x /\
                                      real_lt
                                      (real_mul x
                                      (real_sub (real_of_num n)
                                      (real_of_num 2)))
                                      (real_mul x (real_of_num 4)) [296]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&m - &2")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,295;
                                  real_lt
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))
                                  (real_of_num 4) [297]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,296;
                                  real_lt
                                  (real_sub (real_of_num m)
                                  (real_of_num 2))
                                  (real_of_num 4) /\
                                  real_lt
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))
                                  (real_of_num 4) [298]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,287,297;
                                  n = 3
                                  ==> m = 3
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [299]
                                  proof
                                    assume n = 3 [300];
                                    assume m = 3 [301];
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [302]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,301,300;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,301,300,302;
                                  n = 4
                                  ==> m = 3
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [303]
                                  proof
                                    assume n = 4 [304];
                                    assume m = 3 [305];
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [306]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,305,304;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,305,304,306;
                                  n = 5
                                  ==> m = 3
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [307]
                                  proof
                                    assume n = 5 [308];
                                    assume m = 3 [309];
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [310]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,309,308;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,309,308,310;
                                  n = 3
                                  ==> m = 4
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [311]
                                  proof
                                    assume n = 3 [312];
                                    assume m = 4 [313];
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [314]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,313,312;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,313,312,314;
                                  n = 4
                                  ==> m = 4
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [315]
                                  proof
                                    assume n = 4 [316];
                                    assume m = 4 [317];
                                    ~(E * 16 = 4 * 4 * (E + 2)) [318]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,317,316;
                                    E * 2 * (4 + 4) = 4 * 4 * (E + 2)
                                    ==> 4 = 3 \/
                                        4 = 3 \/
                                        4 = 3 \/
                                        4 = 5 /\ 4 = 3 \/
                                        4 = 3 /\ 4 = 5 [319]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,317,316,318;
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [320]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,317,316,319;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,317,316,320;
                                  n = 5
                                  ==> m = 4
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [321]
                                  proof
                                    assume n = 5 [322];
                                    assume m = 4 [323];
                                    ~(E * 18 = 4 * 5 * (E + 2)) [324]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,323,322;
                                    E * 2 * (4 + 5) = 4 * 5 * (E + 2)
                                    ==> 4 = 3 /\ 5 = 3 \/
                                        5 = 3 \/
                                        4 = 3 /\ 5 = 4 \/
                                        4 = 5 /\ 5 = 3 \/
                                        4 = 3 [325]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,323,322,324;
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [326]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,323,322,325;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,323,322,326;
                                  n = 3
                                  ==> m = 5
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [327]
                                  proof
                                    assume n = 3 [328];
                                    assume m = 5 [329];
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [330]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,329,328;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,329,328,330;
                                  n = 4
                                  ==> m = 5
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [331]
                                  proof
                                    assume n = 4 [332];
                                    assume m = 5 [333];
                                    ~(E * 18 = 5 * 4 * (E + 2)) [334]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,333,332;
                                    E * 2 * (5 + 4) = 5 * 4 * (E + 2)
                                    ==> 5 = 3 /\ 4 = 3 \/
                                        5 = 4 /\ 4 = 3 \/
                                        5 = 3 \/
                                        4 = 3 \/
                                        5 = 3 /\ 4 = 5 [335]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,333,332,334;
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [336]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,333,332,335;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,333,332,336;
                                  n = 5
                                  ==> m = 5
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [337]
                                  proof
                                    assume n = 5 [338];
                                    assume m = 5 [339];
                                    ~(E * 20 = 5 * 5 * (E + 2)) [340]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,339,338;
                                    E * 2 * (5 + 5) = 5 * 5 * (E + 2)
                                    ==> 5 = 3 \/
                                        5 = 4 /\ 5 = 3 \/
                                        5 = 3 /\ 5 = 4 \/
                                        5 = 3 [341]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,339,338,340;
                                    E * 2 * (m + n) = m * n * (E + 2)
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [342]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,339,338,341;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "E * 2 * (m + n) = m * n * (E + 2)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,339,338,342;
                                  (m = 3 \/ m = 4 \/ m = 5) /\
                                  (n = 3 \/ n = 4 \/ n = 5)
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [343]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 9 (STRIP_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,299,303,307,311,315,321,327,331,337;
                                  m <= 5 /\ n <= 5
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [344]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term "3 <= m ==> (m <= 5 <=> m = 3 \\/ m = 4 \\/ m = 5)")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,343;
                                  m < 4 + 2 /\ n < 4 + 2
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [345]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "m < 4 + 2 <=> m <= 5")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,344;
                                  real_lt
                                  (real_sub (real_of_num m)
                                  (real_of_num 2))
                                  (real_of_num 4) /\
                                  real_lt
                                  (real_sub (real_of_num n)
                                  (real_of_num 2))
                                  (real_of_num 4)
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [346]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_SUB_RADD; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,345;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&m - &2:real < &4 /\\ &n - &2 < &4") MP_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,277,298,346;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,275,276;
                              ~(m * n < 2 * (m + n))
                              ==> E * 2 * (m + n) = m * n * (E + 2)
                              ==> m = 3 /\ n = 3 \/
                                  m = 4 /\ n = 3 \/
                                  m = 3 /\ n = 4 \/
                                  m = 5 /\ n = 3 \/
                                  m = 3 /\ n = 5 [347]
                              proof
                                assume ~(m * n < 2 * (m + n)) [348];
                                E * 2 * (m + n) = m * n * (E + 2)
                                ==> m = 3 /\ n = 3 \/
                                    m = 4 /\ n = 3 \/
                                    m = 3 /\ n = 4 \/
                                    m = 5 /\ n = 3 \/
                                    m = 3 /\ n = 5 [349]
                                proof
                                  assume E * 2 * (m + n) =
                                         m * n * (E + 2) [350];
                                  E * 2 * (m + n) = m * n * (E + 2)
                                  ==> 2 * (m + n) <= m * n
                                  ==> m = 3 /\ n = 3 \/
                                      m = 4 /\ n = 3 \/
                                      m = 3 /\ n = 4 \/
                                      m = 5 /\ n = 3 \/
                                      m = 3 /\ n = 5 [351]
                                  proof
                                    assume E * 2 * (m + n) =
                                           m * n * (E + 2) [352];
                                    assume 2 * (m + n) <= m * n [353];
                                    E = 0 \/ 2 * (m + n) <= m * n [354]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352;
                                    E * 2 * (m + n) <= E * m * n [355]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352,354;
                                    ~(2 = 0 \/ m = 0 \/ n = 0) [356]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352;
                                    ~(2 * m * n = 0) [357]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_EQ_0]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352,356;
                                    2 * m * n = 0
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [358]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352,357;
                                    E * 2 * (m + n) <= E * m * n
                                    ==> m = 3 /\ n = 3 \/
                                        m = 4 /\ n = 3 \/
                                        m = 3 /\ n = 4 \/
                                        m = 5 /\ n = 3 \/
                                        m = 3 /\ n = 5 [359]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "m * n * (E + 2) <= E * m * n <=>\n                                  2 * m * n = 0")]),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352,358;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "E * 2 * (m + n) <= E * m * n") MP_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,353,352,355,359;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,348,350,351;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,348,349;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m * n < 2 * (m + n)")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,273,274,347;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "3 <= n") ASSUME_TAC),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,270,271,272;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 2")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,248,249,269;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),6,5,4,3,236,235,234,233,232,231,230,229,228,227,226,237,247;
                      CARD
                      {e | e face_of p /\ aff_dim e = (int_of_num 1)} *
                      2 *
                      (m + n) =
                      m *
                      n *
                      (CARD
                       {e | e face_of p /\ aff_dim e = (int_of_num 1)} +
                       2)
                      ==> m = 3 /\ n = 3 \/
                          m = 4 /\ n = 3 \/
                          m = 3 /\ n = 4 \/
                          m = 5 /\ n = 3 \/
                          m = 3 /\ n = 5 [360]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "E = CARD {e:real^3->bool | e face_of p /\\ aff_dim e = &1}")),6,5,4,3,128,127,130,137,160,164,166,206,208,224,225;
                      m *
                      2 *
                      CARD
                      {e | e face_of p /\ aff_dim e = (int_of_num 1)} +
                      n *
                      2 *
                      CARD
                      {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
                      m *
                      n *
                      (CARD
                       {e | e face_of p /\ aff_dim e = (int_of_num 1)} +
                       2)
                      ==> m = 3 /\ n = 3 \/
                          m = 4 /\ n = 3 \/
                          m = 3 /\ n = 4 \/
                          m = 5 /\ n = 3 \/
                          m = 3 /\ n = 5 [361]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "m * 2 * e + n * 2 * e = m * n * (e + 2) <=>\n                          e * 2 * (m + n) = m * n * (e + 2)")]),6,5,4,3,128,127,130,137,160,164,166,206,208,224,360;
                      m *
                      n *
                      CARD
                      {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
                      n *
                      m *
                      CARD
                      {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
                      m *
                      n *
                      (CARD
                       {e | e face_of p /\ aff_dim e = (int_of_num 1)} +
                       2)
                      ==> m = 3 /\ n = 3 \/
                          m = 4 /\ n = 3 \/
                          m = 3 /\ n = 4 \/
                          m = 5 /\ n = 3 \/
                          m = 3 /\ n = 5 [362]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,137,160,164,166,206,208,224,361;
                      (!m n.
                           m *
                           n *
                           CARD
                           {v' | v' face_of p /\
                                 aff_dim v' = (int_of_num 0)} +
                           n *
                           m *
                           CARD
                           {f | f face_of p /\
                                aff_dim f = (int_of_num 2)} =
                           m *
                           n *
                           (CARD
                            {e | e face_of p /\
                                 aff_dim e = (int_of_num 1)} +
                            2))
                      ==> m = 3 /\ n = 3 \/
                          m = 4 /\ n = 3 \/
                          m = 3 /\ n = 4 \/
                          m = 5 /\ n = 3 \/
                          m = 3 /\ n = 5 [363]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "n:num"]))),6,5,4,3,128,127,130,137,160,164,166,206,208,224,362;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (NUM_RING
           (parse_term
              "v + f = e + 2 ==> !m n. m * n * v + n * m * f = m * n * (e + 2)"))))),6,5,4,3,128,127,130,137,160,164,166,206,208,224,363;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,5,4,3,128,127,130,137,160,164,166,206,208,209,223;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "3 <= m ==> ~(m = 0)"))))),6,5,4,3,128,127,130,137,160,164,166,206,207;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "3 <= m") ASSUME_TAC),6,5,4,3,128,127,130,137,160,164,166,204,205;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,128,127,130,137,160,164,165;
            6 <= CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
            ==> m = 3 /\ n = 3 \/
                m = 4 /\ n = 3 \/
                m = 3 /\ n = 4 \/
                m = 5 /\ n = 3 \/
                m = 3 /\ n = 5 [364]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "CARD {e:real^3->bool | e face_of p /\\ aff_dim e = &1} = 0")),6,5,4,3,128,127,130,137,160,161,163;
            (4 <=
             CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} /\
             4 <= CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}
             ==> 6 <=
                 CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)})
            ==> m = 3 /\ n = 3 \/
                m = 4 /\ n = 3 \/
                m = 3 /\ n = 4 \/
                m = 5 /\ n = 3 \/
                m = 3 /\ n = 5 [365]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,128,127,130,137,160,364;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term "v + f = e + 2 ==> 4 <= v /\\ 4 <= f ==> 6 <= e"))))),6,5,4,3,128,127,130,137,160,365;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "4 <= CARD {f:real^3->bool | f face_of p /\\ aff_dim f = &2}")
  ASSUME_TAC),6,5,4,3,128,127,130,137,158,159;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "4 <= CARD {v:real^3->bool | v face_of p /\\ aff_dim v = &0}")
  ASSUME_TAC),6,5,4,3,128,127,130,135,136;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ASSUME_TAC
     (MATCH_MP (ARITH_RULE (parse_term "(a + b) - c = 2 ==> a + b = c + 2"))))),6,5,4,3,128,127,129;
    m * CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} /\
    n * CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} =
    2 * CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)}
    ==> (CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
    CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}) -
    CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
    2
    ==> m = 3 /\ n = 3 \/
    m = 4 /\ n = 3 \/
    m = 3 /\ n = 4 \/
    m = 5 /\ n = 3 \/
    m = 3 /\ n = 5 [366]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,126;
    (CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
    CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}) -
    CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
    2
    ==> m = 3 /\ n = 3 \/
    m = 4 /\ n = 3 \/
    m = 3 /\ n = 4 \/
    m = 5 /\ n = 3 \/
    m = 3 /\ n = 5 [367] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "m * CARD {f:real^3->bool | f face_of p /\\ aff_dim f = &2} =\n    2 * CARD {e | e face_of p /\\ aff_dim e = &1} /\\\n    n * CARD {v | v face_of p /\\ aff_dim v = &0} =\n    2 * CARD {e | e face_of p /\\ aff_dim e = &1}")
  MP_TAC),6,5,4,3,125,366;
    (polytope p /\ aff_dim p = (int_of_num 3)
    ==> (CARD {v' | v' face_of p /\ aff_dim v' = (int_of_num 0)} +
    CARD {f | f face_of p /\ aff_dim f = (int_of_num 2)}) -
    CARD {e | e face_of p /\ aff_dim e = (int_of_num 1)} =
    2)
    ==> m = 3 /\ n = 3 \/
    m = 4 /\ n = 3 \/
    m = 3 /\ n = 4 \/
    m = 5 /\ n = 3 \/
    m = 3 /\ n = 5 [368]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,367;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:real^3->bool") EULER_RELATION)),6,5,4,3,368;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* If-and-only-if version.                                                   *)
(* ------------------------------------------------------------------------- *)

let PLATONIC_SOLIDS = Miz3_inline.prove
 (`!m n.
   (?p:real^3->bool.
     polytope p /\ aff_dim p = &3 /\
     (!f. f face_of p /\ aff_dim(f) = &2
          ==> CARD {e | e face_of p /\ aff_dim(e) = &1 /\ e SUBSET f} = m) /\
     (!v. v face_of p /\ aff_dim(v) = &0
          ==> CARD {e | e face_of p /\ aff_dim(e) = &1 /\ v SUBSET e} = n)) <=>
     m = 3 /\ n = 3 \/       // Tetrahedron
     m = 4 /\ n = 3 \/       // Cube
     m = 3 /\ n = 4 \/       // Octahedron
     m = 5 /\ n = 3 \/       // Dodecahedron
     m = 3 /\ n = 5          // Icosahedron`,
  ("@binding:100/platonic.ml:1829:4:PLATONIC_SOLIDS:0", {miz|!m n. ((exists p.
     polytope p /\
     aff_dim p = &3 /\
     (forall f.
          f face_of p /\ aff_dim f = &2
          ==> CARD
              {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                   aff_dim (e :real^3->bool) = &1 /\
                                   (e :real^3->bool) SUBSET f} =
              m) /\
     (forall v.
          v face_of p /\ aff_dim v = &0
          ==> CARD
              {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                   aff_dim (e :real^3->bool) = &1 /\
                                   v SUBSET (e :real^3->bool)} =
              n)) <=>
m = 3 /\ n = 3 \/
m = 4 /\ n = 3 \/
m = 3 /\ n = 4 \/
m = 5 /\ n = 3 \/
m = 3 /\ n = 5)
proof
  let m n be num;
  (exists p.
       polytope p /\
       aff_dim p = &3 /\
       (forall f.
            f face_of p /\ aff_dim f = &2
            ==> CARD
                {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                     aff_dim (e :real^3->bool) = &1 /\
                                     (e :real^3->bool) SUBSET f} =
                m) /\
       (forall v.
            v face_of p /\ aff_dim v = &0
            ==> CARD
                {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                     aff_dim (e :real^3->bool) = &1 /\
                                     v SUBSET (e :real^3->bool)} =
                n))
  ==> m = 3 /\ n = 3 \/
      m = 4 /\ n = 3 \/
      m = 3 /\ n = 4 \/
      m = 5 /\ n = 3 \/
      m = 3 /\ n = 5 [forward] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; PLATONIC_SOLIDS_LIMITS];
  m = 3 /\ n = 3 \/
  m = 4 /\ n = 3 \/
  m = 3 /\ n = 4 \/
  m = 5 /\ n = 3 \/
  m = 3 /\ n = 5
  ==> (exists p.
           polytope p /\
           aff_dim p = &3 /\
           (forall f.
                f face_of p /\ aff_dim f = &2
                ==> CARD
                    {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                         aff_dim (e :real^3->bool) = &1 /\
                                         (e :real^3->bool) SUBSET f} =
                    m) /\
           (forall v.
                v face_of p /\ aff_dim v = &0
                ==> CARD
                    {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                         aff_dim (e :real^3->bool) = &1 /\
                                         v SUBSET (e :real^3->bool)} =
                    n)) [backward]
  proof
    now [branch]
      assume m = 3 [hyp];
      assume n = 3 [hyp2];
      thus exists p.
          polytope p /\
          aff_dim p = &3 /\
          (forall f.
               f face_of p /\ aff_dim f = &2
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        (e :real^3->bool) SUBSET f} =
                   m) /\
          (forall v.
               v face_of p /\ aff_dim v = &0
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        v SUBSET (e :real^3->bool)} =
                   n)
      proof
        take std_tetrahedron;
        (FINITE :(real^3->bool)->bool)
        {vector [&1; &1; &1], vector [-- &1; -- &1; &1],
         vector [-- &1; &1; -- &1], vector [&1; -- &1; -- &1]} [sufficient3] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY];
        (polytope :(real^3->bool)->bool)
        (convex hull
         {vector [&1; &1; &1], vector [-- &1; -- &1; &1],
          vector [-- &1; &1; -- &1], vector [&1; -- &1; -- &1]}) [sufficient2] by MATCH_MP_TAC POLYTOPE_CONVEX_HULL, sufficient3;
        polytope std_tetrahedron [sufficient] by REWRITE_TAC [std_tetrahedron], sufficient2;
      qed by ASM_REWRITE_TAC
        [TETRAHEDRON_EDGES_PER_VERTEX;
        TETRAHEDRON_EDGES_PER_FACE;
        STD_TETRAHEDRON_FULLDIM], hyp, hyp2, sufficient;
    end;
    now [branch2]
      assume m = 4 [hyp3];
      assume n = 3 [hyp4];
      thus exists p.
          polytope p /\
          aff_dim p = &3 /\
          (forall f.
               f face_of p /\ aff_dim f = &2
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        (e :real^3->bool) SUBSET f} =
                   m) /\
          (forall v.
               v face_of p /\ aff_dim v = &0
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        v SUBSET (e :real^3->bool)} =
                   n)
      proof
        take std_cube;
        (FINITE :(real^3->bool)->bool)
        {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
         vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
         vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
         vector [-- &1; -- &1; -- &1]} [sufficient6] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY];
        (polytope :(real^3->bool)->bool)
        (convex hull
         {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
          vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
          vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
          vector [-- &1; -- &1; -- &1]}) [sufficient5] by MATCH_MP_TAC POLYTOPE_CONVEX_HULL, sufficient6;
        polytope std_cube [sufficient4] by REWRITE_TAC [std_cube], sufficient5;
      qed by ASM_REWRITE_TAC
        [CUBE_EDGES_PER_VERTEX; CUBE_EDGES_PER_FACE; STD_CUBE_FULLDIM], hyp3, hyp4, sufficient4;
    end;
    now [branch3]
      assume m = 3 [hyp5];
      assume n = 4 [hyp6];
      thus exists p.
          polytope p /\
          aff_dim p = &3 /\
          (forall f.
               f face_of p /\ aff_dim f = &2
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        (e :real^3->bool) SUBSET f} =
                   m) /\
          (forall v.
               v face_of p /\ aff_dim v = &0
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        v SUBSET (e :real^3->bool)} =
                   n)
      proof
        take std_octahedron;
        (FINITE :(real^3->bool)->bool)
        {vector [&1; &0; &0], vector [-- &1; &0; &0], vector [&0; &0; &1],
         vector [&0; &0; -- &1], vector [&0; &1; &0], vector [&0; -- &1; &0]} [sufficient9] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY];
        (polytope :(real^3->bool)->bool)
        (convex hull
         {vector [&1; &0; &0], vector [-- &1; &0; &0], vector [&0; &0; &1],
          vector [&0; &0; -- &1], vector [&0; &1; &0], vector [&0; -- &1; &0]}) [sufficient8] by MATCH_MP_TAC POLYTOPE_CONVEX_HULL, sufficient9;
        polytope std_octahedron [sufficient7] by REWRITE_TAC [std_octahedron], sufficient8;
      qed by ASM_REWRITE_TAC
        [OCTAHEDRON_EDGES_PER_VERTEX;
        OCTAHEDRON_EDGES_PER_FACE;
        STD_OCTAHEDRON_FULLDIM], hyp5, hyp6, sufficient7;
    end;
    now [branch4]
      assume m = 5 [hyp7];
      assume n = 3 [hyp8];
      thus exists p.
          polytope p /\
          aff_dim p = &3 /\
          (forall f.
               f face_of p /\ aff_dim f = &2
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        (e :real^3->bool) SUBSET f} =
                   m) /\
          (forall v.
               v face_of p /\ aff_dim v = &0
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        v SUBSET (e :real^3->bool)} =
                   n)
      proof
        take std_dodecahedron;
        (FINITE :(real^3->bool)->bool)
        {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
         vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
         vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
         vector [-- &1; -- &1; -- &1],
         vector
         [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
         vector
         [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
          -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
         vector
         [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
         vector
         [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
          -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
         vector
         [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
         vector
         [-- &1 / &2 + &1 / &2 * sqrt (&5);
          -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
         vector
         [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
         vector
         [&1 / &2 + -- &1 / &2 * sqrt (&5);
          -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
         vector
         [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
         vector
         [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
          -- &1 / &2 + &1 / &2 * sqrt (&5)],
         vector
         [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
         vector
         [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
          &1 / &2 + -- &1 / &2 * sqrt (&5)]} [sufficient12] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY];
        (polytope :(real^3->bool)->bool)
        (convex hull
         {vector [&1; &1; &1], vector [&1; &1; -- &1], vector [&1; -- &1; &1],
          vector [&1; -- &1; -- &1], vector [-- &1; &1; &1],
          vector [-- &1; &1; -- &1], vector [-- &1; -- &1; &1],
          vector [-- &1; -- &1; -- &1],
          vector
          [&0; -- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
          vector
          [&0; -- &1 / &2 + &1 / &2 * sqrt (&5);
           -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
          vector
          [&0; &1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5)],
          vector
          [&0; &1 / &2 + -- &1 / &2 * sqrt (&5);
           -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
          vector
          [-- &1 / &2 + &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
          vector
          [-- &1 / &2 + &1 / &2 * sqrt (&5);
           -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
          vector
          [&1 / &2 + -- &1 / &2 * sqrt (&5); &1 / &2 + &1 / &2 * sqrt (&5); &0],
          vector
          [&1 / &2 + -- &1 / &2 * sqrt (&5);
           -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
          vector
          [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1 / &2 + &1 / &2 * sqrt (&5)],
          vector
          [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
           -- &1 / &2 + &1 / &2 * sqrt (&5)],
          vector
          [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1 / &2 + -- &1 / &2 * sqrt (&5)],
          vector
          [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0;
           &1 / &2 + -- &1 / &2 * sqrt (&5)]}) [sufficient11] by MATCH_MP_TAC POLYTOPE_CONVEX_HULL, sufficient12;
        polytope std_dodecahedron [sufficient10] by REWRITE_TAC [STD_DODECAHEDRON], sufficient11;
      qed by ASM_REWRITE_TAC
        [DODECAHEDRON_EDGES_PER_VERTEX;
        DODECAHEDRON_EDGES_PER_FACE;
        STD_DODECAHEDRON_FULLDIM], hyp7, hyp8, sufficient10;
    end;
    now [branch5]
      assume m = 3 [hyp9];
      assume n = 5 [hyp10];
      thus exists p.
          polytope p /\
          aff_dim p = &3 /\
          (forall f.
               f face_of p /\ aff_dim f = &2
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        (e :real^3->bool) SUBSET f} =
                   m) /\
          (forall v.
               v face_of p /\ aff_dim v = &0
               ==> CARD
                   {(e :real^3->bool) | (e :real^3->bool) face_of p /\
                                        aff_dim (e :real^3->bool) = &1 /\
                                        v SUBSET (e :real^3->bool)} =
                   n)
      proof
        take std_icosahedron;
        (FINITE :(real^3->bool)->bool)
        {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
         vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
         vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
         vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
         vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
         vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
         vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
         vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
         vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
         vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
         vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
         vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]} [sufficient15] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY];
        (polytope :(real^3->bool)->bool)
        (convex hull
         {vector [&0; &1; &1 / &2 + &1 / &2 * sqrt (&5)],
          vector [&0; &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
          vector [&0; -- &1; &1 / &2 + &1 / &2 * sqrt (&5)],
          vector [&0; -- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5)],
          vector [&1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
          vector [&1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
          vector [-- &1; &1 / &2 + &1 / &2 * sqrt (&5); &0],
          vector [-- &1; -- &1 / &2 + -- &1 / &2 * sqrt (&5); &0],
          vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; &1],
          vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; &1],
          vector [&1 / &2 + &1 / &2 * sqrt (&5); &0; -- &1],
          vector [-- &1 / &2 + -- &1 / &2 * sqrt (&5); &0; -- &1]}) [sufficient14] by MATCH_MP_TAC POLYTOPE_CONVEX_HULL, sufficient15;
        polytope std_icosahedron [sufficient13] by REWRITE_TAC [STD_ICOSAHEDRON], sufficient14;
      qed by ASM_REWRITE_TAC
        [ICOSAHEDRON_EDGES_PER_VERTEX;
        ICOSAHEDRON_EDGES_PER_FACE;
        STD_ICOSAHEDRON_FULLDIM], hyp9, hyp10, sufficient13;
    end;
  qed by STRIP_TAC, branch, branch2, branch3, branch4, branch5;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the regular polyhedra do have all edges and faces congruent.    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("congruent",(12,"right"));;

let congruent = new_definition
 `(s:real^N->bool) congruent (t:real^N->bool) <=>
        ?c f. orthogonal_transformation f /\ t = IMAGE (\x. c + f x) s`;;

let CONGRUENT_SIMPLE = Miz3_inline.prove
 (`(?A:real^3^3. orthogonal_matrix A /\ IMAGE (\x:real^3. A ** x) s = t)
   ==> (convex hull s) congruent (convex hull t)`,
  ("@binding:100/platonic.ml:1881:4:CONGRUENT_SIMPLE:0", {miz|parameter s t be real^3->bool;
(exists A. orthogonal_matrix A /\ IMAGE (\x. A ** x) s = t)
==> convex hull s congruent convex hull t
proof
  now [sufficient]
    let A be real^3^3;
    assume orthogonal_matrix A [hyp];
    thus convex hull s congruent convex hull IMAGE (\x. A ** x) s
    proof
      exists c f.
          orthogonal_transformation f /\
          IMAGE (\x. A ** x) (convex hull s) =
          IMAGE (\x. c + f x) (convex hull s) [sufficient3]
      proof
        take (vec :num->real^3) 0;
        take \x. A ** x;
        linear (\x. A ** x) /\ orthogonal_matrix (matrix (\x. A ** x)) [sufficient4] by ASM_SIMP_TAC [MATRIX_OF_MATRIX_VECTOR_MUL; MATRIX_VECTOR_MUL_LINEAR], hyp;
      qed by REWRITE_TAC [VECTOR_ADD_LID; ORTHOGONAL_TRANSFORMATION_MATRIX], sufficient4;
      convex hull s congruent IMAGE (\x. A ** x) (convex hull s) [sufficient2] by REWRITE_TAC [congruent], sufficient3;
    qed by SIMP_TAC [CONVEX_HULL_LINEAR_IMAGE; MATRIX_VECTOR_MUL_LINEAR], hyp, sufficient2;
  end;
qed by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM))), sufficient;
|miz}));;

let CONGRUENT_SEGMENTS = Miz3_inline.prove
 (`!a b c d:real^N.
        dist(a,b) = dist(c,d)
        ==> segment[a,b] congruent segment[c,d]`,
  ("@binding:100/platonic.ml:1892:4:CONGRUENT_SEGMENTS:0", {miz|!(a:real^N) b c d. (dist (a,b) = dist (c,d) ==> segment [a,b] congruent segment [c,d])
proof
  let a b c d be real^N;
  assume dist (a,b) = dist (c,d) [hyp];
  norm (b - a) = norm (d - c) [first]
  proof
    dist (a,b) = dist (c,d) ==> norm (b - a) = norm (d - c) [sufficient2] by NORM_ARITH_TAC;
  qed by MATCH_MP_TAC, sufficient2, hyp;
  ((exists f. orthogonal_transformation f /\ f (b - a) = d - c)
  ==> segment [a,b] congruent segment [c,d]) [second]
  proof
    now [sufficient3]
      let f be real^N->real^N;
      assume orthogonal_transformation f [hyp2];
      assume f (b - a) = d - c [hyp3];
      thus (segment [a,b] congruent segment [c,d])
      proof
        exists c' f.
            orthogonal_transformation f /\
            segment [c,d] = IMAGE (\x. c' + f x) (segment [a,b]) [sufficient4]
        proof
          take c - f a;
          take f;
          linear f [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP ORTHOGONAL_TRANSFORMATION_LINEAR)) THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3;
          (\x. c - f a + f x) = (\x. c - f a + x) o f [first2] by REWRITE_TAC [FUN_EQ_THM; o_THM];
          orthogonal_transformation f /\
          segment [c,d] = IMAGE ((\x. c - f a + x) o f) (segment [a,b]) [second2]
          proof
            c = c - f a + f a [first3] by VECTOR_ARITH_TAC, hyp, hyp2, hyp3, fact;
            {d} = {c - f a + f b} [second3]
            proof
              d = c - f a + f b [sufficient9] by (REWRITE_TAC
                [VECTOR_ARITH `d:real^N = c - a + b <=> b - a = d - c`] THEN ASM_MESON_TAC [LINEAR_SUB]), hyp, hyp2, hyp3, fact;
              (INSERT) d = (INSERT) (c - f a + f b) [sufficient8] by AP_TERM_TAC, sufficient9;
            qed by AP_THM_TAC, hyp, hyp2, hyp3, fact, sufficient8;
            {c, d} = {c - f a + f a, c - f a + f b} [sufficient7] by BINOP_TAC, hyp, hyp2, hyp3, fact, first3, second3;
            convex hull {c, d} = convex hull {c - f a + f a, c - f a + f b} [sufficient6] by AP_TERM_TAC, sufficient7;
            convex hull {c, d} =
            convex hull IMAGE (\x. c - f a + x) (IMAGE f {a, b}) [sufficient5] by REWRITE_TAC [IMAGE_CLAUSES], sufficient6;
          qed by ASM_SIMP_TAC
            [GSYM CONVEX_HULL_LINEAR_IMAGE;
            SEGMENT_CONVEX_HULL;
            IMAGE_o;
            GSYM CONVEX_HULL_TRANSLATION], hyp, hyp2, hyp3, fact, sufficient5;
        qed by SUBGOAL_THEN
          `(\x. (c - f a) + (f:real^N->real^N) x) = (\x. (c - f a) + x) o f`
          SUBST1_TAC, hyp, hyp2, hyp3, fact, first2, second2;
      qed by REWRITE_TAC [congruent], sufficient4;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `f:real^N->real^N` STRIP_ASSUME_TAC), hyp, sufficient3;
  ((norm (b - a) = norm (d - c)
   ==> (exists f. orthogonal_transformation f /\ f (b - a) = d - c))
  ==> segment [a,b] congruent segment [c,d]) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL [`b - a:real^N`; `d - c:real^N`]
     ORTHOGONAL_TRANSFORMATION_EXISTS), hyp, sufficient;
|miz}));;

let compute_dist =
  let mk_sub = mk_binop `(-):real^3->real^3->real^3`
  and dot_tm = `(dot):real^3->real^3->real` in
  fun v1 v2 -> let vth = VECTOR3_SUB_CONV(mk_sub v1 v2) in
               let dth = CONV_RULE(RAND_CONV VECTOR3_DOT_CONV)
                          (MK_COMB(AP_TERM dot_tm vth,vth)) in
               rand(concl dth);;

let le_rat5 =
  let mk_le = mk_binop `(<=):real->real->bool` and t_tm = `T` in
  fun r1 r2 -> rand(concl(REAL_RAT5_LE_CONV(mk_le r1 r2))) = t_tm;;

let three_adjacent_points s =
  match s with
  | x::t -> let (y,_)::(z,_)::_ =
              sort (fun (_,r1) (_,r2) -> le_rat5 r1 r2)
                   (map (fun y -> y,compute_dist x y) t) in
            x,y,z
  | _ -> failwith "three_adjacent_points: no points";;

let mk_33matrix =
  let a11_tm = `a11:real`
  and a12_tm = `a12:real`
  and a13_tm = `a13:real`
  and a21_tm = `a21:real`
  and a22_tm = `a22:real`
  and a23_tm = `a23:real`
  and a31_tm = `a31:real`
  and a32_tm = `a32:real`
  and a33_tm = `a33:real`
  and pat_tm =
   `vector[vector[a11; a12; a13];
           vector[a21; a22; a23];
           vector[a31; a32; a33]]:real^3^3` in
  fun [a11;a12;a13;a21;a22;a23;a31;a32;a33] ->
    vsubst[a11,a11_tm;
           a12,a12_tm;
           a13,a13_tm;
           a21,a21_tm;
           a22,a22_tm;
           a23,a23_tm;
           a31,a31_tm;
           a32,a32_tm;
           a33,a33_tm] pat_tm;;

let MATRIX_VECTOR_MUL_3 = Miz3_inline.prove
 (`(vector[vector[a11;a12;a13];
           vector[a21; a22; a23];
           vector[a31; a32; a33]]:real^3^3) **
   (vector[x1;x2;x3]:real^3) =
   vector[a11 * x1 + a12 * x2 + a13 * x3;
          a21 * x1 + a22 * x2 + a23 * x3;
          a31 * x1 + a32 * x2 + a33 * x3]`,
  ("@binding:100/platonic.ml:1961:4:MATRIX_VECTOR_MUL_3:0", {miz|parameter a11 a12 a13 a21 a22 a23 a31 x1 a32 x2 a33 x3 be real;
((vector :(real^3)list->real^3^3)
[vector [a11; a12; a13]; vector [a21; a22; a23]; vector [a31; a32; a33]] **
vector [x1; x2; x3] =
vector
[a11 * x1 + a12 * x2 + a13 * x3; a21 * x1 + a22 * x2 + a23 * x3;
 a31 * x1 + a32 * x2 + a33 * x3]) by (SIMP_TAC [CART_EQ; matrix_vector_mul; LAMBDA_BETA] THEN REWRITE_TAC [DIMINDEX_3; FORALL_3; SUM_3; VECTOR_3]);
|miz}));;

let MATRIX_LEMMA = Miz3_inline.prove
 (`!A:real^3^3.
   A ** x1 = x2 /\
   A ** y1 = y2 /\
   A ** z1 = z2 <=>
   (vector [x1; y1; z1]:real^3^3) ** (row 1 A:real^3) =
   vector [x2$1; y2$1; z2$1] /\
   (vector [x1; y1; z1]:real^3^3) ** (row 2 A:real^3) =
   vector [x2$2; y2$2; z2$2] /\
   (vector [x1; y1; z1]:real^3^3) ** (row 3 A:real^3) =
   vector [x2$3; y2$3; z2$3]`,
  ("@binding:100/platonic.ml:1972:4:MATRIX_LEMMA:0", {miz|parameter x1 y1 z1 x2 y2 z2 be real^3;
!A. (A ** x1 = x2 /\ A ** y1 = y2 /\ A ** z1 = z2 <=>
(vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 1 A =
vector [x2$1; y2$1; z2$1] /\
(vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 2 A =
vector [x2$2; y2$2; z2$2] /\
(vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 3 A =
vector [x2$3; y2$3; z2$3])
proof
  forall (A :real^3^3).
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3)) (\j. (A :real^3^3)$i$j * x1$j) =
               x2$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3)) (\j. (A :real^3^3)$i$j * y1$j) =
               y2$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3)) (\j. (A :real^3^3)$i$j * z1$j) =
               z2$i) <=>
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3))
               (\j.
                    (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j *
                    (A :real^3^3)$1$j) =
               (vector :(real)list->real^3) [x2$1; y2$1; z2$1]$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3))
               (\j.
                    (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j *
                    (A :real^3^3)$2$j) =
               (vector :(real)list->real^3) [x2$2; y2$2; z2$2]$i) /\
      (forall i.
           1 <= i /\ i <= dimindex (:3)
           ==> sum (1..dimindex (:3))
               (\j.
                    (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j *
                    (A :real^3^3)$3$j) =
               (vector :(real)list->real^3) [x2$3; y2$3; z2$3]$i) [sufficient] by (REWRITE_TAC [FORALL_3; DIMINDEX_3; VECTOR_3; SUM_3] THEN REAL_ARITH_TAC);
qed by SIMP_TAC [CART_EQ; transp; matrix_vector_mul; row; VECTOR_3; LAMBDA_BETA], sufficient;
|miz}));;

let MATRIX_BY_CRAMER_LEMMA = Miz3_inline.prove
 (`!A:real^3^3.
        ~(det(vector[x1; y1; z1]:real^3^3) = &0)
        ==> (A ** x1 = x2 /\
             A ** y1 = y2 /\
             A ** z1 = z2 <=>
             A = lambda m k. det((lambda i j.
                                  if j = k
                                  then (vector[x2$m; y2$m; z2$m]:real^3)$i
                                  else (vector[x1; y1; z1]:real^3^3)$i$j)
                                 :real^3^3) /
                             det(vector[x1;y1;z1]:real^3^3))`,
  ("@binding:100/platonic.ml:1986:4:MATRIX_BY_CRAMER_LEMMA:0", {miz|parameter x2 y2 z2 x1 y1 z1 be real^3;
!A. (~((det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) =
  &0)
==> (A ** x1 = x2 /\ A ** y1 = y2 /\ A ** z1 = z2 <=>
     A =
     (lambda m k.
          (det :real^3^3->real)
          (lambda i j.
               if j = k
               then (vector :(real)list->real^3) [x2$m; y2$m; z2$m]$i
               else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
          (det :real^3^3->real)
          ((vector :(real^3)list->real^3^3) [x1; y1; z1]))))
proof
  let A be real^3^3;
  assume ~(det (vector [x1; y1; z1]) = &0) [hyp];
  ((((=) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
         ((((=) :real->real->bool)
           (((($) :real^3->num->real)
             (((lambda) :(num->real)->real^3)
              (\(j :num).
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3) (A :real^3^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (j :num))))) (i :num)))
          (((($) :real^3->num->real)
            (((lambda) :(num->real)->real^3)
             (\(k :num).
              (((real_div :real->real->real)
                ((det :real^3^3->real)
                 (((lambda) :(num->real^3)->real^3^3)
                  (\(i :num).
                   (((lambda) :(num->real)->real^3)
                    (\(j :num).
                     ((((COND :bool->real->real->real)
                        ((((=) :num->num->bool) (j :num)) (k :num)))
                       (((($) :real^3->num->real)
                         ((vector :(real)list->real^3)
                          (((CONS :real->(real)list->(real)list)
                            (((($) :real^3->num->real) (x2 :real^3))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((CONS :real->(real)list->(real)list)
                             (((($) :real^3->num->real) (y2 :real^3))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (((CONS :real->(real)list->(real)list)
                              (((($) :real^3->num->real) (z2 :real^3))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (NIL :(real)list)))))) (i :num)))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         (i :num))) (j :num)))))))))
               ((det :real^3^3->real)
                ((vector :(real^3)list->real^3^3)
                 (((CONS :real^3->(real^3)list->(real^3)list)
                   (x1 :real^3))
                  (((CONS :real^3->(real^3)list->(real^3)list)
                    (y1 :real^3))
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (z1 :real^3)) (NIL :(real^3)list)))))))))) (i :num)))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(i :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (i :num)))
            ((((<=) :num->num->bool) (i :num))
             ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
          ((((=) :real->real->bool)
            (((($) :real^3->num->real)
              (((lambda) :(num->real)->real^3)
               (\(j :num).
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (j :num))))) (i :num)))
           (((($) :real^3->num->real)
             (((lambda) :(num->real)->real^3)
              (\(k :num).
               (((real_div :real->real->real)
                 ((det :real^3^3->real)
                  (((lambda) :(num->real^3)->real^3^3)
                   (\(i :num).
                    (((lambda) :(num->real)->real^3)
                     (\(j :num).
                      ((((COND :bool->real->real->real)
                         ((((=) :num->num->bool) (j :num)) (k :num)))
                        (((($) :real^3->num->real)
                          ((vector :(real)list->real^3)
                           (((CONS :real->(real)list->(real)list)
                             (((($) :real^3->num->real) (x2 :real^3))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((CONS :real->(real)list->(real)list)
                              (((($) :real^3->num->real) (y2 :real^3))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((CONS :real->(real)list->(real)list)
                               (((($) :real^3->num->real) (z2 :real^3))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              (NIL :(real)list)))))) (i :num)))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          (i :num))) (j :num)))))))))
                ((det :real^3^3->real)
                 ((vector :(real^3)list->real^3^3)
                  (((CONS :real^3->(real^3)list->(real^3)list)
                    (x1 :real^3))
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (y1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (z1 :real^3)) (NIL :(real^3)list))))))))))
            (i :num)))))))
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
         ((((=) :real->real->bool)
           (((($) :real^3->num->real)
             (((lambda) :(num->real)->real^3)
              (\(j :num).
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3) (A :real^3^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (j :num))))) (i :num)))
          (((($) :real^3->num->real)
            (((lambda) :(num->real)->real^3)
             (\(k :num).
              (((real_div :real->real->real)
                ((det :real^3^3->real)
                 (((lambda) :(num->real^3)->real^3^3)
                  (\(i :num).
                   (((lambda) :(num->real)->real^3)
                    (\(j :num).
                     ((((COND :bool->real->real->real)
                        ((((=) :num->num->bool) (j :num)) (k :num)))
                       (((($) :real^3->num->real)
                         ((vector :(real)list->real^3)
                          (((CONS :real->(real)list->(real)list)
                            (((($) :real^3->num->real) (x2 :real^3))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((CONS :real->(real)list->(real)list)
                             (((($) :real^3->num->real) (y2 :real^3))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((CONS :real->(real)list->(real)list)
                              (((($) :real^3->num->real) (z2 :real^3))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (NIL :(real)list)))))) (i :num)))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         (i :num))) (j :num)))))))))
               ((det :real^3^3->real)
                ((vector :(real^3)list->real^3^3)
                 (((CONS :real^3->(real^3)list->(real^3)list)
                   (x1 :real^3))
                  (((CONS :real^3->(real^3)list->(real^3)list)
                    (y1 :real^3))
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (z1 :real^3)) (NIL :(real^3)list)))))))))) (i :num)))))))))
   (((!) :(num->bool)->bool)
    (\(i :num).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
        ((((<=) :num->num->bool) (i :num))
         ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
      (((!) :(num->bool)->bool)
       (\(i' :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i' :num)))
           ((((<=) :num->num->bool) (i' :num))
            ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
         ((((=) :real->real->bool)
           (((($) :real^3->num->real)
             (((($) :real^3^3->num->real^3) (A :real^3^3)) (i :num)))
            (i' :num)))
          (((($) :real^3->num->real)
            (((($) :real^3^3->num->real^3)
              (((lambda) :(num->real^3)->real^3^3)
               (\(m :num).
                (((lambda) :(num->real)->real^3)
                 (\(k :num).
                  (((real_div :real->real->real)
                    ((det :real^3^3->real)
                     (((lambda) :(num->real^3)->real^3^3)
                      (\(i :num).
                       (((lambda) :(num->real)->real^3)
                        (\(j :num).
                         ((((COND :bool->real->real->real)
                            ((((=) :num->num->bool) (j :num)) (k :num)))
                           (((($) :real^3->num->real)
                             ((vector :(real)list->real^3)
                              (((CONS :real->(real)list->(real)list)
                                (((($) :real^3->num->real) (x2 :real^3))
                                 (m :num)))
                               (((CONS :real->(real)list->(real)list)
                                 (((($) :real^3->num->real) (y2 :real^3))
                                  (m :num)))
                                (((CONS :real->(real)list->(real)list)
                                  (((($) :real^3->num->real)
                                    (z2 :real^3)) (m :num)))
                                 (NIL :(real)list)))))) (i :num)))
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             (i :num))) (j :num)))))))))
                   ((det :real^3^3->real)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))))))))
             (i :num))) (i' :num)))))))))) [sufficient3] by (SIMP_TAC [LAMBDA_BETA] THEN REWRITE_TAC [DIMINDEX_3; FORALL_3]), hyp;
  row 1 A =
  (lambda k.
       (det :real^3^3->real)
       (lambda i j.
            if j = k
            then (vector :(real)list->real^3) [x2$1; y2$1; z2$1]$i
            else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
       (det :real^3^3->real)
       ((vector :(real^3)list->real^3^3) [x1; y1; z1])) /\
  row 2 A =
  (lambda k.
       (det :real^3^3->real)
       (lambda i j.
            if j = k
            then (vector :(real)list->real^3) [x2$2; y2$2; z2$2]$i
            else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
       (det :real^3^3->real)
       ((vector :(real^3)list->real^3^3) [x1; y1; z1])) /\
  row 3 A =
  (lambda k.
       (det :real^3^3->real)
       (lambda i j.
            if j = k
            then (vector :(real)list->real^3) [x2$3; y2$3; z2$3]$i
            else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
       (det :real^3^3->real)
       ((vector :(real^3)list->real^3^3) [x1; y1; z1])) <=>
  A =
  (lambda m k.
       (det :real^3^3->real)
       (lambda i j.
            if j = k
            then (vector :(real)list->real^3) [x2$m; y2$m; z2$m]$i
            else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
       (det :real^3^3->real)
       ((vector :(real^3)list->real^3^3) [x1; y1; z1])) [sufficient2] by REWRITE_TAC [CART_EQ; row], sufficient3;
  (vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 1 A =
  (vector :(real)list->real^3) [x2$1; y2$1; z2$1] /\
  (vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 2 A =
  (vector :(real)list->real^3) [x2$2; y2$2; z2$2] /\
  (vector :(real^3)list->real^3^3) [x1; y1; z1] ** row 3 A =
  (vector :(real)list->real^3) [x2$3; y2$3; z2$3] <=>
  A =
  (lambda m k.
       (det :real^3^3->real)
       (lambda i j.
            if j = k
            then (vector :(real)list->real^3) [x2$m; y2$m; z2$m]$i
            else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
       (det :real^3^3->real)
       ((vector :(real^3)list->real^3^3) [x1; y1; z1])) [sufficient] by ASM_SIMP_TAC [CRAMER], hyp, sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [MATRIX_LEMMA], hyp, sufficient;
|miz}));;

let MATRIX_BY_CRAMER = Miz3_inline.prove
 (`!A:real^3^3 x1 y1 z1 x2 y2 z2.
        let d = det(vector[x1; y1; z1]:real^3^3) in
        ~(d = &0)
        ==> (A ** x1 = x2 /\
             A ** y1 = y2 /\
             A ** z1 = z2 <=>
               A$1$1 =
               (x2$1 * y1$2 * z1$3 +
                x1$2 * y1$3 * z2$1 +
                x1$3 * y2$1 * z1$2 -
                x2$1 * y1$3 * z1$2 -
                x1$2 * y2$1 * z1$3 -
                x1$3 * y1$2 * z2$1) / d /\
               A$1$2 =
               (x1$1 * y2$1 * z1$3 +
                x2$1 * y1$3 * z1$1 +
                x1$3 * y1$1 * z2$1 -
                x1$1 * y1$3 * z2$1 -
                x2$1 * y1$1 * z1$3 -
                x1$3 * y2$1 * z1$1) / d /\
               A$1$3 =
               (x1$1 * y1$2 * z2$1 +
                x1$2 * y2$1 * z1$1 +
                x2$1 * y1$1 * z1$2 -
                x1$1 * y2$1 * z1$2 -
                x1$2 * y1$1 * z2$1 -
                x2$1 * y1$2 * z1$1) / d /\
               A$2$1 =
               (x2$2 * y1$2 * z1$3 +
                x1$2 * y1$3 * z2$2 +
                x1$3 * y2$2 * z1$2 -
                x2$2 * y1$3 * z1$2 -
                x1$2 * y2$2 * z1$3 -
                x1$3 * y1$2 * z2$2) / d /\
               A$2$2 =
               (x1$1 * y2$2 * z1$3 +
                x2$2 * y1$3 * z1$1 +
                x1$3 * y1$1 * z2$2 -
                x1$1 * y1$3 * z2$2 -
                x2$2 * y1$1 * z1$3 -
                x1$3 * y2$2 * z1$1) / d /\
               A$2$3 =
               (x1$1 * y1$2 * z2$2 +
                x1$2 * y2$2 * z1$1 +
                x2$2 * y1$1 * z1$2 -
                x1$1 * y2$2 * z1$2 -
                x1$2 * y1$1 * z2$2 -
                x2$2 * y1$2 * z1$1) / d /\
               A$3$1 =
               (x2$3 * y1$2 * z1$3 +
                x1$2 * y1$3 * z2$3 +
                x1$3 * y2$3 * z1$2 -
                x2$3 * y1$3 * z1$2 -
                x1$2 * y2$3 * z1$3 -
                x1$3 * y1$2 * z2$3) / d /\
               A$3$2 =
               (x1$1 * y2$3 * z1$3 +
                x2$3 * y1$3 * z1$1 +
                x1$3 * y1$1 * z2$3 -
                x1$1 * y1$3 * z2$3 -
                x2$3 * y1$1 * z1$3 -
                x1$3 * y2$3 * z1$1) / d /\
               A$3$3 =
               (x1$1 * y1$2 * z2$3 +
                x1$2 * y2$3 * z1$1 +
                x2$3 * y1$1 * z1$2 -
                x1$1 * y2$3 * z1$2 -
                x1$2 * y1$1 * z2$3 -
                x2$3 * y1$2 * z1$1) / d)`,
  ("@binding:100/platonic.ml:2002:4:MATRIX_BY_CRAMER:0", {miz|!(A:real^3^3) x1 y1 z1 x2 y2 z2. (let d = det (vector [x1; y1; z1]) in
~(d = &0)
==> (A ** x1 = x2 /\ A ** y1 = y2 /\ A ** z1 = z2 <=>
     A$1$1 =
     (x2$1 * y1$2 * z1$3 +
      x1$2 * y1$3 * z2$1 +
      x1$3 * y2$1 * z1$2 -
      x2$1 * y1$3 * z1$2 -
      x1$2 * y2$1 * z1$3 -
      x1$3 * y1$2 * z2$1) /
     d /\
     A$1$2 =
     (x1$1 * y2$1 * z1$3 +
      x2$1 * y1$3 * z1$1 +
      x1$3 * y1$1 * z2$1 -
      x1$1 * y1$3 * z2$1 -
      x2$1 * y1$1 * z1$3 -
      x1$3 * y2$1 * z1$1) /
     d /\
     A$1$3 =
     (x1$1 * y1$2 * z2$1 +
      x1$2 * y2$1 * z1$1 +
      x2$1 * y1$1 * z1$2 -
      x1$1 * y2$1 * z1$2 -
      x1$2 * y1$1 * z2$1 -
      x2$1 * y1$2 * z1$1) /
     d /\
     A$2$1 =
     (x2$2 * y1$2 * z1$3 +
      x1$2 * y1$3 * z2$2 +
      x1$3 * y2$2 * z1$2 -
      x2$2 * y1$3 * z1$2 -
      x1$2 * y2$2 * z1$3 -
      x1$3 * y1$2 * z2$2) /
     d /\
     A$2$2 =
     (x1$1 * y2$2 * z1$3 +
      x2$2 * y1$3 * z1$1 +
      x1$3 * y1$1 * z2$2 -
      x1$1 * y1$3 * z2$2 -
      x2$2 * y1$1 * z1$3 -
      x1$3 * y2$2 * z1$1) /
     d /\
     A$2$3 =
     (x1$1 * y1$2 * z2$2 +
      x1$2 * y2$2 * z1$1 +
      x2$2 * y1$1 * z1$2 -
      x1$1 * y2$2 * z1$2 -
      x1$2 * y1$1 * z2$2 -
      x2$2 * y1$2 * z1$1) /
     d /\
     A$3$1 =
     (x2$3 * y1$2 * z1$3 +
      x1$2 * y1$3 * z2$3 +
      x1$3 * y2$3 * z1$2 -
      x2$3 * y1$3 * z1$2 -
      x1$2 * y2$3 * z1$3 -
      x1$3 * y1$2 * z2$3) /
     d /\
     A$3$2 =
     (x1$1 * y2$3 * z1$3 +
      x2$3 * y1$3 * z1$1 +
      x1$3 * y1$1 * z2$3 -
      x1$1 * y1$3 * z2$3 -
      x2$3 * y1$1 * z1$3 -
      x1$3 * y2$3 * z1$1) /
     d /\
     A$3$3 =
     (x1$1 * y1$2 * z2$3 +
      x1$2 * y2$3 * z1$1 +
      x2$3 * y1$1 * z1$2 -
      x1$1 * y2$3 * z1$2 -
      x1$2 * y1$1 * z2$3 -
      x2$3 * y1$2 * z1$1) /
     d))
proof
  let A be real^3^3;
  let x1 y1 z1 x2 y2 z2 be real^3;
  ~(det (vector [x1; y1; z1]) = &0)
  ==> (A ** x1 = x2 /\ A ** y1 = y2 /\ A ** z1 = z2 <=>
       A$1$1 =
       (x2$1 * y1$2 * z1$3 +
        x1$2 * y1$3 * z2$1 +
        x1$3 * y2$1 * z1$2 -
        x2$1 * y1$3 * z1$2 -
        x1$2 * y2$1 * z1$3 -
        x1$3 * y1$2 * z2$1) /
       det (vector [x1; y1; z1]) /\
       A$1$2 =
       (x1$1 * y2$1 * z1$3 +
        x2$1 * y1$3 * z1$1 +
        x1$3 * y1$1 * z2$1 -
        x1$1 * y1$3 * z2$1 -
        x2$1 * y1$1 * z1$3 -
        x1$3 * y2$1 * z1$1) /
       det (vector [x1; y1; z1]) /\
       A$1$3 =
       (x1$1 * y1$2 * z2$1 +
        x1$2 * y2$1 * z1$1 +
        x2$1 * y1$1 * z1$2 -
        x1$1 * y2$1 * z1$2 -
        x1$2 * y1$1 * z2$1 -
        x2$1 * y1$2 * z1$1) /
       det (vector [x1; y1; z1]) /\
       A$2$1 =
       (x2$2 * y1$2 * z1$3 +
        x1$2 * y1$3 * z2$2 +
        x1$3 * y2$2 * z1$2 -
        x2$2 * y1$3 * z1$2 -
        x1$2 * y2$2 * z1$3 -
        x1$3 * y1$2 * z2$2) /
       det (vector [x1; y1; z1]) /\
       A$2$2 =
       (x1$1 * y2$2 * z1$3 +
        x2$2 * y1$3 * z1$1 +
        x1$3 * y1$1 * z2$2 -
        x1$1 * y1$3 * z2$2 -
        x2$2 * y1$1 * z1$3 -
        x1$3 * y2$2 * z1$1) /
       det (vector [x1; y1; z1]) /\
       A$2$3 =
       (x1$1 * y1$2 * z2$2 +
        x1$2 * y2$2 * z1$1 +
        x2$2 * y1$1 * z1$2 -
        x1$1 * y2$2 * z1$2 -
        x1$2 * y1$1 * z2$2 -
        x2$2 * y1$2 * z1$1) /
       det (vector [x1; y1; z1]) /\
       A$3$1 =
       (x2$3 * y1$2 * z1$3 +
        x1$2 * y1$3 * z2$3 +
        x1$3 * y2$3 * z1$2 -
        x2$3 * y1$3 * z1$2 -
        x1$2 * y2$3 * z1$3 -
        x1$3 * y1$2 * z2$3) /
       det (vector [x1; y1; z1]) /\
       A$3$2 =
       (x1$1 * y2$3 * z1$3 +
        x2$3 * y1$3 * z1$1 +
        x1$3 * y1$1 * z2$3 -
        x1$1 * y1$3 * z2$3 -
        x2$3 * y1$1 * z1$3 -
        x1$3 * y2$3 * z1$1) /
       det (vector [x1; y1; z1]) /\
       A$3$3 =
       (x1$1 * y1$2 * z2$3 +
        x1$2 * y2$3 * z1$1 +
        x2$3 * y1$1 * z1$2 -
        x1$1 * y2$3 * z1$2 -
        x1$2 * y1$1 * z2$3 -
        x2$3 * y1$2 * z1$1) /
       det (vector [x1; y1; z1])) [sufficient]
  proof
    assume ~(det (vector [x1; y1; z1]) = &0) [hyp];
    (forall i.
         1 <= i /\ i <= 3
         ==> (forall i'.
                  1 <= i' /\ i' <= 3
                  ==> A$i$i' =
                      ((if 1 = i' then x2$i else x1$1) *
                       (if 2 = i' then y2$i else y1$2) *
                       (if 3 = i' then z2$i else z1$3) +
                       (if 2 = i' then x2$i else x1$2) *
                       (if 3 = i' then y2$i else y1$3) *
                       (if 1 = i' then z2$i else z1$1) +
                       (if 3 = i' then x2$i else x1$3) *
                       (if 1 = i' then y2$i else y1$1) *
                       (if 2 = i' then z2$i else z1$2) -
                       (if 1 = i' then x2$i else x1$1) *
                       (if 3 = i' then y2$i else y1$3) *
                       (if 2 = i' then z2$i else z1$2) -
                       (if 2 = i' then x2$i else x1$2) *
                       (if 1 = i' then y2$i else y1$1) *
                       (if 3 = i' then z2$i else z1$3) -
                       (if 3 = i' then x2$i else x1$3) *
                       (if 2 = i' then y2$i else y1$2) *
                       (if 1 = i' then z2$i else z1$1)) /
                      (x1$1 * y1$2 * z1$3 +
                       x1$2 * y1$3 * z1$1 +
                       x1$3 * y1$1 * z1$2 -
                       x1$1 * y1$3 * z1$2 -
                       x1$2 * y1$1 * z1$3 -
                       x1$3 * y1$2 * z1$1))) <=>
    A$1$1 =
    (x2$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$1 +
     x1$3 * y2$1 * z1$2 -
     x2$1 * y1$3 * z1$2 -
     x1$2 * y2$1 * z1$3 -
     x1$3 * y1$2 * z2$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$1$2 =
    (x1$1 * y2$1 * z1$3 +
     x2$1 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$1 -
     x1$1 * y1$3 * z2$1 -
     x2$1 * y1$1 * z1$3 -
     x1$3 * y2$1 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$1$3 =
    (x1$1 * y1$2 * z2$1 +
     x1$2 * y2$1 * z1$1 +
     x2$1 * y1$1 * z1$2 -
     x1$1 * y2$1 * z1$2 -
     x1$2 * y1$1 * z2$1 -
     x2$1 * y1$2 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$2$1 =
    (x2$2 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$2 +
     x1$3 * y2$2 * z1$2 -
     x2$2 * y1$3 * z1$2 -
     x1$2 * y2$2 * z1$3 -
     x1$3 * y1$2 * z2$2) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$2$2 =
    (x1$1 * y2$2 * z1$3 +
     x2$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$2 -
     x1$1 * y1$3 * z2$2 -
     x2$2 * y1$1 * z1$3 -
     x1$3 * y2$2 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$2$3 =
    (x1$1 * y1$2 * z2$2 +
     x1$2 * y2$2 * z1$1 +
     x2$2 * y1$1 * z1$2 -
     x1$1 * y2$2 * z1$2 -
     x1$2 * y1$1 * z2$2 -
     x2$2 * y1$2 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$3$1 =
    (x2$3 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$3 +
     x1$3 * y2$3 * z1$2 -
     x2$3 * y1$3 * z1$2 -
     x1$2 * y2$3 * z1$3 -
     x1$3 * y1$2 * z2$3) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$3$2 =
    (x1$1 * y2$3 * z1$3 +
     x2$3 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$3 -
     x1$1 * y1$3 * z2$3 -
     x2$3 * y1$1 * z1$3 -
     x1$3 * y2$3 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) /\
    A$3$3 =
    (x1$1 * y1$2 * z2$3 +
     x1$2 * y2$3 * z1$1 +
     x2$3 * y1$1 * z1$2 -
     x1$1 * y2$3 * z1$2 -
     x1$2 * y1$1 * z2$3 -
     x2$3 * y1$2 * z1$1) /
    (x1$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z1$2 -
     x1$1 * y1$3 * z1$2 -
     x1$2 * y1$1 * z1$3 -
     x1$3 * y1$2 * z1$1) [sufficient4] by REWRITE_TAC [FORALL_3; ARITH; VECTOR_3; CONJ_ACI];
    ((((=) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
         (((!) :(num->bool)->bool)
          (\(i' :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (i' :num)))
              ((((<=) :num->num->bool) (i' :num))
               ((dimindex :(3->bool)->num) (UNIV :3->bool)))))
            ((((=) :real->real->bool)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3) (A :real^3^3)) (i :num)))
               (i' :num)))
             (((($) :real^3->num->real)
               (((($) :real^3^3->num->real^3)
                 (((lambda) :(num->real^3)->real^3^3)
                  (\(m :num).
                   (((lambda) :(num->real)->real^3)
                    (\(k :num).
                     (((real_div :real->real->real)
                       (((real_add :real->real->real)
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               (((lambda) :(num->real^3)->real^3^3)
                                (\(i :num).
                                 (((lambda) :(num->real)->real^3)
                                  (\(j :num).
                                   ((((COND :bool->real->real->real)
                                      ((((=) :num->num->bool) (j :num))
                                       (k :num)))
                                     (((($) :real^3->num->real)
                                       ((vector :(real)list->real^3)
                                        (((CONS :real->(real)list->(real)list)
                                          (((($) :real^3->num->real)
                                            (x2 :real^3)) (m :num)))
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (y2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (z2 :real^3)) (m :num)))
                                           (NIL :(real)list)))))) (i :num)))
                                    (((($) :real^3->num->real)
                                      (((($) :real^3^3->num->real^3)
                                        ((vector :(real^3)list->real^3^3)
                                         (((CONS :real^3->(real^3)list->(real^3)list)
                                           (x1 :real^3))
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (y1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (z1 :real^3))
                                            (NIL :(real^3)list))))))
                                       (i :num))) (j :num))))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                (((lambda) :(num->real^3)->real^3^3)
                                 (\(i :num).
                                  (((lambda) :(num->real)->real^3)
                                   (\(j :num).
                                    ((((COND :bool->real->real->real)
                                       ((((=) :num->num->bool) (j :num))
                                        (k :num)))
                                      (((($) :real^3->num->real)
                                        ((vector :(real)list->real^3)
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (x2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (y2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (z2 :real^3)) (m :num)))
                                            (NIL :(real)list))))))
                                       (i :num)))
                                     (((($) :real^3->num->real)
                                       (((($) :real^3^3->num->real^3)
                                         ((vector :(real^3)list->real^3^3)
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (x1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (y1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (z1 :real^3))
                                             (NIL :(real^3)list))))))
                                        (i :num))) (j :num))))))))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               (((lambda) :(num->real^3)->real^3^3)
                                (\(i :num).
                                 (((lambda) :(num->real)->real^3)
                                  (\(j :num).
                                   ((((COND :bool->real->real->real)
                                      ((((=) :num->num->bool) (j :num))
                                       (k :num)))
                                     (((($) :real^3->num->real)
                                       ((vector :(real)list->real^3)
                                        (((CONS :real->(real)list->(real)list)
                                          (((($) :real^3->num->real)
                                            (x2 :real^3)) (m :num)))
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (y2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (z2 :real^3)) (m :num)))
                                           (NIL :(real)list)))))) (i :num)))
                                    (((($) :real^3->num->real)
                                      (((($) :real^3^3->num->real^3)
                                        ((vector :(real^3)list->real^3^3)
                                         (((CONS :real^3->(real^3)list->(real^3)list)
                                           (x1 :real^3))
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (y1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (z1 :real^3))
                                            (NIL :(real^3)list))))))
                                       (i :num))) (j :num))))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        (((real_add :real->real->real)
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                (((lambda) :(num->real^3)->real^3^3)
                                 (\(i :num).
                                  (((lambda) :(num->real)->real^3)
                                   (\(j :num).
                                    ((((COND :bool->real->real->real)
                                       ((((=) :num->num->bool) (j :num))
                                        (k :num)))
                                      (((($) :real^3->num->real)
                                        ((vector :(real)list->real^3)
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (x2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (y2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (z2 :real^3)) (m :num)))
                                            (NIL :(real)list))))))
                                       (i :num)))
                                     (((($) :real^3->num->real)
                                       (((($) :real^3^3->num->real^3)
                                         ((vector :(real^3)list->real^3^3)
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (x1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (y1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (z1 :real^3))
                                             (NIL :(real^3)list))))))
                                        (i :num))) (j :num))))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((real_mul :real->real->real)
                             (((($) :real^3->num->real)
                               (((($) :real^3^3->num->real^3)
                                 (((lambda) :(num->real^3)->real^3^3)
                                  (\(i :num).
                                   (((lambda) :(num->real)->real^3)
                                    (\(j :num).
                                     ((((COND :bool->real->real->real)
                                        ((((=) :num->num->bool) (j :num))
                                         (k :num)))
                                       (((($) :real^3->num->real)
                                         ((vector :(real)list->real^3)
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (x2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (y2 :real^3)) (m :num)))
                                            (((CONS :real->(real)list->(real)list)
                                              (((($) :real^3->num->real)
                                                (z2 :real^3)) (m :num)))
                                             (NIL :(real)list))))))
                                        (i :num)))
                                      (((($) :real^3->num->real)
                                        (((($) :real^3^3->num->real^3)
                                          ((vector :(real^3)list->real^3^3)
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (x1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (y1 :real^3))
                                             (((CONS :real^3->(real^3)list->(real^3)list)
                                               (z1 :real^3))
                                              (NIL :(real^3)list))))))
                                         (i :num))) (j :num))))))))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                (((lambda) :(num->real^3)->real^3^3)
                                 (\(i :num).
                                  (((lambda) :(num->real)->real^3)
                                   (\(j :num).
                                    ((((COND :bool->real->real->real)
                                       ((((=) :num->num->bool) (j :num))
                                        (k :num)))
                                      (((($) :real^3->num->real)
                                        ((vector :(real)list->real^3)
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (x2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (y2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (z2 :real^3)) (m :num)))
                                            (NIL :(real)list))))))
                                       (i :num)))
                                     (((($) :real^3->num->real)
                                       (((($) :real^3^3->num->real^3)
                                         ((vector :(real^3)list->real^3^3)
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (x1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (y1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (z1 :real^3))
                                             (NIL :(real^3)list))))))
                                        (i :num))) (j :num))))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         (((real_sub :real->real->real)
                           (((real_sub :real->real->real)
                             (((real_sub :real->real->real)
                               (((real_mul :real->real->real)
                                 (((($) :real^3->num->real)
                                   (((($) :real^3^3->num->real^3)
                                     (((lambda) :(num->real^3)->real^3^3)
                                      (\(i :num).
                                       (((lambda) :(num->real)->real^3)
                                        (\(j :num).
                                         ((((COND :bool->real->real->real)
                                            ((((=) :num->num->bool)
                                              (j :num)) (k :num)))
                                           (((($) :real^3->num->real)
                                             ((vector :(real)list->real^3)
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (x2 :real^3)) (m :num)))
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (y2 :real^3)) (m :num)))
                                                (((CONS :real->(real)list->(real)list)
                                                  (((($) :real^3->num->real)
                                                    (z2 :real^3)) (m :num)))
                                                 (NIL :(real)list))))))
                                            (i :num)))
                                          (((($) :real^3->num->real)
                                            (((($) :real^3^3->num->real^3)
                                              ((vector :(real^3)list->real^3^3)
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (x1 :real^3))
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (y1 :real^3))
                                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                                   (z1 :real^3))
                                                  (NIL :(real^3)list))))))
                                             (i :num))) (j :num))))))))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((real_mul :real->real->real)
                                  (((($) :real^3->num->real)
                                    (((($) :real^3^3->num->real^3)
                                      (((lambda) :(num->real^3)->real^3^3)
                                       (\(i :num).
                                        (((lambda) :(num->real)->real^3)
                                         (\(j :num).
                                          ((((COND :bool->real->real->real)
                                             ((((=) :num->num->bool)
                                               (j :num)) (k :num)))
                                            (((($) :real^3->num->real)
                                              ((vector :(real)list->real^3)
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (x2 :real^3)) (m :num)))
                                                (((CONS :real->(real)list->(real)list)
                                                  (((($) :real^3->num->real)
                                                    (y2 :real^3)) (m :num)))
                                                 (((CONS :real->(real)list->(real)list)
                                                   (((($) :real^3->num->real)
                                                     (z2 :real^3))
                                                    (m :num)))
                                                  (NIL :(real)list))))))
                                             (i :num)))
                                           (((($) :real^3->num->real)
                                             (((($) :real^3^3->num->real^3)
                                               ((vector :(real^3)list->real^3^3)
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (x1 :real^3))
                                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                                   (y1 :real^3))
                                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                                    (z1 :real^3))
                                                   (NIL :(real^3)list))))))
                                              (i :num))) (j :num))))))))
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (((($) :real^3->num->real)
                                   (((($) :real^3^3->num->real^3)
                                     (((lambda) :(num->real^3)->real^3^3)
                                      (\(i :num).
                                       (((lambda) :(num->real)->real^3)
                                        (\(j :num).
                                         ((((COND :bool->real->real->real)
                                            ((((=) :num->num->bool)
                                              (j :num)) (k :num)))
                                           (((($) :real^3->num->real)
                                             ((vector :(real)list->real^3)
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (x2 :real^3)) (m :num)))
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (y2 :real^3)) (m :num)))
                                                (((CONS :real->(real)list->(real)list)
                                                  (((($) :real^3->num->real)
                                                    (z2 :real^3)) (m :num)))
                                                 (NIL :(real)list))))))
                                            (i :num)))
                                          (((($) :real^3->num->real)
                                            (((($) :real^3^3->num->real^3)
                                              ((vector :(real^3)list->real^3^3)
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (x1 :real^3))
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (y1 :real^3))
                                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                                   (z1 :real^3))
                                                  (NIL :(real^3)list))))))
                                             (i :num))) (j :num))))))))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))))
                              (((real_mul :real->real->real)
                                (((($) :real^3->num->real)
                                  (((($) :real^3^3->num->real^3)
                                    (((lambda) :(num->real^3)->real^3^3)
                                     (\(i :num).
                                      (((lambda) :(num->real)->real^3)
                                       (\(j :num).
                                        ((((COND :bool->real->real->real)
                                           ((((=) :num->num->bool)
                                             (j :num)) (k :num)))
                                          (((($) :real^3->num->real)
                                            ((vector :(real)list->real^3)
                                             (((CONS :real->(real)list->(real)list)
                                               (((($) :real^3->num->real)
                                                 (x2 :real^3)) (m :num)))
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (y2 :real^3)) (m :num)))
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (z2 :real^3)) (m :num)))
                                                (NIL :(real)list))))))
                                           (i :num)))
                                         (((($) :real^3->num->real)
                                           (((($) :real^3^3->num->real^3)
                                             ((vector :(real^3)list->real^3^3)
                                              (((CONS :real^3->(real^3)list->(real^3)list)
                                                (x1 :real^3))
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (y1 :real^3))
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (z1 :real^3))
                                                 (NIL :(real^3)list))))))
                                            (i :num))) (j :num))))))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((real_mul :real->real->real)
                                 (((($) :real^3->num->real)
                                   (((($) :real^3^3->num->real^3)
                                     (((lambda) :(num->real^3)->real^3^3)
                                      (\(i :num).
                                       (((lambda) :(num->real)->real^3)
                                        (\(j :num).
                                         ((((COND :bool->real->real->real)
                                            ((((=) :num->num->bool)
                                              (j :num)) (k :num)))
                                           (((($) :real^3->num->real)
                                             ((vector :(real)list->real^3)
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (x2 :real^3)) (m :num)))
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (y2 :real^3)) (m :num)))
                                                (((CONS :real->(real)list->(real)list)
                                                  (((($) :real^3->num->real)
                                                    (z2 :real^3)) (m :num)))
                                                 (NIL :(real)list))))))
                                            (i :num)))
                                          (((($) :real^3->num->real)
                                            (((($) :real^3^3->num->real^3)
                                              ((vector :(real^3)list->real^3^3)
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (x1 :real^3))
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (y1 :real^3))
                                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                                   (z1 :real^3))
                                                  (NIL :(real^3)list))))))
                                             (i :num))) (j :num))))))))
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((($) :real^3->num->real)
                                  (((($) :real^3^3->num->real^3)
                                    (((lambda) :(num->real^3)->real^3^3)
                                     (\(i :num).
                                      (((lambda) :(num->real)->real^3)
                                       (\(j :num).
                                        ((((COND :bool->real->real->real)
                                           ((((=) :num->num->bool)
                                             (j :num)) (k :num)))
                                          (((($) :real^3->num->real)
                                            ((vector :(real)list->real^3)
                                             (((CONS :real->(real)list->(real)list)
                                               (((($) :real^3->num->real)
                                                 (x2 :real^3)) (m :num)))
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (y2 :real^3)) (m :num)))
                                               (((CONS :real->(real)list->(real)list)
                                                 (((($) :real^3->num->real)
                                                   (z2 :real^3)) (m :num)))
                                                (NIL :(real)list))))))
                                           (i :num)))
                                         (((($) :real^3->num->real)
                                           (((($) :real^3^3->num->real^3)
                                             ((vector :(real^3)list->real^3^3)
                                              (((CONS :real^3->(real^3)list->(real^3)list)
                                                (x1 :real^3))
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (y1 :real^3))
                                                (((CONS :real^3->(real^3)list->(real^3)list)
                                                  (z1 :real^3))
                                                 (NIL :(real^3)list))))))
                                            (i :num))) (j :num))))))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))
                            (((real_mul :real->real->real)
                              (((($) :real^3->num->real)
                                (((($) :real^3^3->num->real^3)
                                  (((lambda) :(num->real^3)->real^3^3)
                                   (\(i :num).
                                    (((lambda) :(num->real)->real^3)
                                     (\(j :num).
                                      ((((COND :bool->real->real->real)
                                         ((((=) :num->num->bool) (j :num))
                                          (k :num)))
                                        (((($) :real^3->num->real)
                                          ((vector :(real)list->real^3)
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (x2 :real^3)) (m :num)))
                                            (((CONS :real->(real)list->(real)list)
                                              (((($) :real^3->num->real)
                                                (y2 :real^3)) (m :num)))
                                             (((CONS :real->(real)list->(real)list)
                                               (((($) :real^3->num->real)
                                                 (z2 :real^3)) (m :num)))
                                              (NIL :(real)list))))))
                                         (i :num)))
                                       (((($) :real^3->num->real)
                                         (((($) :real^3^3->num->real^3)
                                           ((vector :(real^3)list->real^3^3)
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (x1 :real^3))
                                             (((CONS :real^3->(real^3)list->(real^3)list)
                                               (y1 :real^3))
                                              (((CONS :real^3->(real^3)list->(real^3)list)
                                                (z1 :real^3))
                                               (NIL :(real^3)list))))))
                                          (i :num))) (j :num))))))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((real_mul :real->real->real)
                               (((($) :real^3->num->real)
                                 (((($) :real^3^3->num->real^3)
                                   (((lambda) :(num->real^3)->real^3^3)
                                    (\(i :num).
                                     (((lambda) :(num->real)->real^3)
                                      (\(j :num).
                                       ((((COND :bool->real->real->real)
                                          ((((=) :num->num->bool) (j :num))
                                           (k :num)))
                                         (((($) :real^3->num->real)
                                           ((vector :(real)list->real^3)
                                            (((CONS :real->(real)list->(real)list)
                                              (((($) :real^3->num->real)
                                                (x2 :real^3)) (m :num)))
                                             (((CONS :real->(real)list->(real)list)
                                               (((($) :real^3->num->real)
                                                 (y2 :real^3)) (m :num)))
                                              (((CONS :real->(real)list->(real)list)
                                                (((($) :real^3->num->real)
                                                  (z2 :real^3)) (m :num)))
                                               (NIL :(real)list))))))
                                          (i :num)))
                                        (((($) :real^3->num->real)
                                          (((($) :real^3^3->num->real^3)
                                            ((vector :(real^3)list->real^3^3)
                                             (((CONS :real^3->(real^3)list->(real^3)list)
                                               (x1 :real^3))
                                              (((CONS :real^3->(real^3)list->(real^3)list)
                                                (y1 :real^3))
                                               (((CONS :real^3->(real^3)list->(real^3)list)
                                                 (z1 :real^3))
                                                (NIL :(real^3)list))))))
                                           (i :num))) (j :num))))))))
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((($) :real^3->num->real)
                                (((($) :real^3^3->num->real^3)
                                  (((lambda) :(num->real^3)->real^3^3)
                                   (\(i :num).
                                    (((lambda) :(num->real)->real^3)
                                     (\(j :num).
                                      ((((COND :bool->real->real->real)
                                         ((((=) :num->num->bool) (j :num))
                                          (k :num)))
                                        (((($) :real^3->num->real)
                                          ((vector :(real)list->real^3)
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (x2 :real^3)) (m :num)))
                                            (((CONS :real->(real)list->(real)list)
                                              (((($) :real^3->num->real)
                                                (y2 :real^3)) (m :num)))
                                             (((CONS :real->(real)list->(real)list)
                                               (((($) :real^3->num->real)
                                                 (z2 :real^3)) (m :num)))
                                              (NIL :(real)list))))))
                                         (i :num)))
                                       (((($) :real^3->num->real)
                                         (((($) :real^3^3->num->real^3)
                                           ((vector :(real^3)list->real^3^3)
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (x1 :real^3))
                                             (((CONS :real^3->(real^3)list->(real^3)list)
                                               (y1 :real^3))
                                              (((CONS :real^3->(real^3)list->(real^3)list)
                                                (z1 :real^3))
                                               (NIL :(real^3)list))))))
                                          (i :num))) (j :num))))))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                (((lambda) :(num->real^3)->real^3^3)
                                 (\(i :num).
                                  (((lambda) :(num->real)->real^3)
                                   (\(j :num).
                                    ((((COND :bool->real->real->real)
                                       ((((=) :num->num->bool) (j :num))
                                        (k :num)))
                                      (((($) :real^3->num->real)
                                        ((vector :(real)list->real^3)
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (x2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (y2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (z2 :real^3)) (m :num)))
                                            (NIL :(real)list))))))
                                       (i :num)))
                                     (((($) :real^3->num->real)
                                       (((($) :real^3^3->num->real^3)
                                         ((vector :(real^3)list->real^3^3)
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (x1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (y1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (z1 :real^3))
                                             (NIL :(real^3)list))))))
                                        (i :num))) (j :num))))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((real_mul :real->real->real)
                             (((($) :real^3->num->real)
                               (((($) :real^3^3->num->real^3)
                                 (((lambda) :(num->real^3)->real^3^3)
                                  (\(i :num).
                                   (((lambda) :(num->real)->real^3)
                                    (\(j :num).
                                     ((((COND :bool->real->real->real)
                                        ((((=) :num->num->bool) (j :num))
                                         (k :num)))
                                       (((($) :real^3->num->real)
                                         ((vector :(real)list->real^3)
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (x2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (y2 :real^3)) (m :num)))
                                            (((CONS :real->(real)list->(real)list)
                                              (((($) :real^3->num->real)
                                                (z2 :real^3)) (m :num)))
                                             (NIL :(real)list))))))
                                        (i :num)))
                                      (((($) :real^3->num->real)
                                        (((($) :real^3^3->num->real^3)
                                          ((vector :(real^3)list->real^3^3)
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (x1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (y1 :real^3))
                                             (((CONS :real^3->(real^3)list->(real^3)list)
                                               (z1 :real^3))
                                              (NIL :(real^3)list))))))
                                         (i :num))) (j :num))))))))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                (((lambda) :(num->real^3)->real^3^3)
                                 (\(i :num).
                                  (((lambda) :(num->real)->real^3)
                                   (\(j :num).
                                    ((((COND :bool->real->real->real)
                                       ((((=) :num->num->bool) (j :num))
                                        (k :num)))
                                      (((($) :real^3->num->real)
                                        ((vector :(real)list->real^3)
                                         (((CONS :real->(real)list->(real)list)
                                           (((($) :real^3->num->real)
                                             (x2 :real^3)) (m :num)))
                                          (((CONS :real->(real)list->(real)list)
                                            (((($) :real^3->num->real)
                                              (y2 :real^3)) (m :num)))
                                           (((CONS :real->(real)list->(real)list)
                                             (((($) :real^3->num->real)
                                               (z2 :real^3)) (m :num)))
                                            (NIL :(real)list))))))
                                       (i :num)))
                                     (((($) :real^3->num->real)
                                       (((($) :real^3^3->num->real^3)
                                         ((vector :(real^3)list->real^3^3)
                                          (((CONS :real^3->(real^3)list->(real^3)list)
                                            (x1 :real^3))
                                           (((CONS :real^3->(real^3)list->(real^3)list)
                                             (y1 :real^3))
                                            (((CONS :real^3->(real^3)list->(real^3)list)
                                              (z1 :real^3))
                                             (NIL :(real^3)list))))))
                                        (i :num))) (j :num))))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))))
                      (((real_add :real->real->real)
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                       (((real_add :real->real->real)
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                ((vector :(real^3)list->real^3^3)
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (x1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (y1 :real^3))
                                   (((CONS :real^3->(real^3)list->(real^3)list)
                                     (z1 :real^3)) (NIL :(real^3)list))))))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))
                        (((real_sub :real->real->real)
                          (((real_sub :real->real->real)
                            (((real_sub :real->real->real)
                              (((real_mul :real->real->real)
                                (((($) :real^3->num->real)
                                  (((($) :real^3^3->num->real^3)
                                    ((vector :(real^3)list->real^3^3)
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (x1 :real^3))
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (y1 :real^3))
                                       (((CONS :real^3->(real^3)list->(real^3)list)
                                         (z1 :real^3)) (NIL :(real^3)list))))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (((real_mul :real->real->real)
                                 (((($) :real^3->num->real)
                                   (((($) :real^3^3->num->real^3)
                                     ((vector :(real^3)list->real^3^3)
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (x1 :real^3))
                                       (((CONS :real^3->(real^3)list->(real^3)list)
                                         (y1 :real^3))
                                        (((CONS :real^3->(real^3)list->(real^3)list)
                                          (z1 :real^3))
                                         (NIL :(real^3)list))))))
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (((($) :real^3->num->real)
                                  (((($) :real^3^3->num->real^3)
                                    ((vector :(real^3)list->real^3^3)
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (x1 :real^3))
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (y1 :real^3))
                                       (((CONS :real^3->(real^3)list->(real^3)list)
                                         (z1 :real^3)) (NIL :(real^3)list))))))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))
                             (((real_mul :real->real->real)
                               (((($) :real^3->num->real)
                                 (((($) :real^3^3->num->real^3)
                                   ((vector :(real^3)list->real^3^3)
                                    (((CONS :real^3->(real^3)list->(real^3)list)
                                      (x1 :real^3))
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (y1 :real^3))
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (z1 :real^3)) (NIL :(real^3)list))))))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((real_mul :real->real->real)
                                (((($) :real^3->num->real)
                                  (((($) :real^3^3->num->real^3)
                                    ((vector :(real^3)list->real^3^3)
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (x1 :real^3))
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (y1 :real^3))
                                       (((CONS :real^3->(real^3)list->(real^3)list)
                                         (z1 :real^3)) (NIL :(real^3)list))))))
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (((($) :real^3->num->real)
                                 (((($) :real^3^3->num->real^3)
                                   ((vector :(real^3)list->real^3^3)
                                    (((CONS :real^3->(real^3)list->(real^3)list)
                                      (x1 :real^3))
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (y1 :real^3))
                                      (((CONS :real^3->(real^3)list->(real^3)list)
                                        (z1 :real^3)) (NIL :(real^3)list))))))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))))
                           (((real_mul :real->real->real)
                             (((($) :real^3->num->real)
                               (((($) :real^3^3->num->real^3)
                                 ((vector :(real^3)list->real^3^3)
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (x1 :real^3))
                                   (((CONS :real^3->(real^3)list->(real^3)list)
                                     (y1 :real^3))
                                    (((CONS :real^3->(real^3)list->(real^3)list)
                                      (z1 :real^3)) (NIL :(real^3)list))))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((real_mul :real->real->real)
                              (((($) :real^3->num->real)
                                (((($) :real^3^3->num->real^3)
                                  ((vector :(real^3)list->real^3^3)
                                   (((CONS :real^3->(real^3)list->(real^3)list)
                                     (x1 :real^3))
                                    (((CONS :real^3->(real^3)list->(real^3)list)
                                      (y1 :real^3))
                                     (((CONS :real^3->(real^3)list->(real^3)list)
                                       (z1 :real^3)) (NIL :(real^3)list))))))
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((($) :real^3->num->real)
                               (((($) :real^3^3->num->real^3)
                                 ((vector :(real^3)list->real^3^3)
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (x1 :real^3))
                                   (((CONS :real^3->(real^3)list->(real^3)list)
                                     (y1 :real^3))
                                    (((CONS :real^3->(real^3)list->(real^3)list)
                                      (z1 :real^3)) (NIL :(real^3)list))))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real)
                              (((($) :real^3^3->num->real^3)
                                ((vector :(real^3)list->real^3^3)
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (x1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (y1 :real^3))
                                   (((CONS :real^3->(real^3)list->(real^3)list)
                                     (z1 :real^3)) (NIL :(real^3)list))))))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))))))))
                (i :num))) (i' :num))))))))))
     ((((/\) :bool->bool->bool)
       ((((=) :real->real->bool)
         (((($) :real^3->num->real)
           (((($) :real^3^3->num->real^3) (A :real^3^3))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (((real_div :real->real->real)
          (((real_add :real->real->real)
            (((real_mul :real->real->real)
              (((($) :real^3->num->real) (x2 :real^3))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (y1 :real^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^3->num->real) (z1 :real^3))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           (((real_add :real->real->real)
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (x1 :real^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (y1 :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real) (z2 :real^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (((real_sub :real->real->real)
              (((real_sub :real->real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y2 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real) (z1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (x2 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (y1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (z1 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (x1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (y2 :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((($) :real^3->num->real) (z1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (x1 :real^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (y1 :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real) (z2 :real^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
         (((real_add :real->real->real)
           (((real_mul :real->real->real)
             (((($) :real^3->num->real)
               (((($) :real^3^3->num->real^3)
                 ((vector :(real^3)list->real^3^3)
                  (((CONS :real^3->(real^3)list->(real^3)list)
                    (x1 :real^3))
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (y1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (z1 :real^3)) (NIL :(real^3)list))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (((real_mul :real->real->real)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((($) :real^3->num->real)
               (((($) :real^3^3->num->real^3)
                 ((vector :(real^3)list->real^3^3)
                  (((CONS :real^3->(real^3)list->(real^3)list)
                    (x1 :real^3))
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (y1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (z1 :real^3)) (NIL :(real^3)list))))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
          (((real_add :real->real->real)
            (((real_mul :real->real->real)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((real_sub :real->real->real)
             (((real_sub :real->real->real)
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
            (((real_mul :real->real->real)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((($) :real^3->num->real)
            (((($) :real^3^3->num->real^3) (A :real^3^3))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((real_div :real->real->real)
           (((real_add :real->real->real)
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (x1 :real^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (y2 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((($) :real^3->num->real) (z1 :real^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (x2 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (y1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (z1 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_sub :real->real->real)
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y1 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (z2 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x1 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z2 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (x2 :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (y1 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((($) :real^3->num->real) (z1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (x1 :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (y2 :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((($) :real^3->num->real) (z1 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
          (((real_add :real->real->real)
            (((real_mul :real->real->real)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3)
                  ((vector :(real^3)list->real^3^3)
                   (((CONS :real^3->(real^3)list->(real^3)list)
                     (x1 :real^3))
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (y1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (z1 :real^3)) (NIL :(real^3)list))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           (((real_add :real->real->real)
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (((real_sub :real->real->real)
              (((real_sub :real->real->real)
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((($) :real^3->num->real)
             (((($) :real^3^3->num->real^3) (A :real^3^3))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((real_div :real->real->real)
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (x1 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (y1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (z2 :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (x1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (y2 :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((($) :real^3->num->real) (z1 :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((real_sub :real->real->real)
                (((real_sub :real->real->real)
                  (((real_sub :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (x2 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (y1 :real^3))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (z1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y2 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (z1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (x1 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (y1 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((($) :real^3->num->real) (z2 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (x2 :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (y1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real) (z1 :real^3))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
           (((real_add :real->real->real)
             (((real_mul :real->real->real)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3)
                   ((vector :(real^3)list->real^3^3)
                    (((CONS :real^3->(real^3)list->(real^3)list)
                      (x1 :real^3))
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (y1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (z1 :real^3)) (NIL :(real^3)list))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_sub :real->real->real)
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((((/\) :bool->bool->bool)
          ((((=) :real->real->bool)
            (((($) :real^3->num->real)
              (((($) :real^3^3->num->real^3) (A :real^3^3))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (((real_div :real->real->real)
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (x2 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (y1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real) (z1 :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (x1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (y1 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real) (z2 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (x1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (y2 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (z1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (x2 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (y1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (z1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (x1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (y1 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real) (z2 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3)
                    ((vector :(real^3)list->real^3^3)
                     (((CONS :real^3->(real^3)list->(real^3)list)
                       (x1 :real^3))
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (y1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (z1 :real^3)) (NIL :(real^3)list))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((real_sub :real->real->real)
                (((real_sub :real->real->real)
                  (((real_sub :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :real->real->bool)
             (((($) :real^3->num->real)
               (((($) :real^3^3->num->real^3) (A :real^3^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((real_div :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real) (x1 :real^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (y2 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real) (z1 :real^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (x2 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (y1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (z1 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_sub :real->real->real)
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (x1 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (y1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((($) :real^3->num->real) (z2 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (x1 :real^3))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (y1 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (z2 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y1 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (z1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (x1 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (y2 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (z1 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3)
                     ((vector :(real^3)list->real^3^3)
                      (((CONS :real^3->(real^3)list->(real^3)list)
                        (x1 :real^3))
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (y1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (z1 :real^3)) (NIL :(real^3)list))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :real->real->bool)
              (((($) :real^3->num->real)
                (((($) :real^3^3->num->real^3) (A :real^3^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((real_div :real->real->real)
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real) (x1 :real^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (y1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real) (z2 :real^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z1 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_sub :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (x2 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (y1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (((($) :real^3->num->real) (z1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (x1 :real^3))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (y2 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (z1 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (x1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (y1 :real^3))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (z2 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x2 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z1 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3)
                      ((vector :(real^3)list->real^3^3)
                       (((CONS :real^3->(real^3)list->(real^3)list)
                         (x1 :real^3))
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (y1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (z1 :real^3)) (NIL :(real^3)list))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_sub :real->real->real)
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :real->real->bool)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3) (A :real^3^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((real_div :real->real->real)
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x2 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z1 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (z2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_sub :real->real->real)
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (x1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real) (y2 :real^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((($) :real^3->num->real) (z1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (x2 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (y1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((($) :real^3->num->real) (z1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (x1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (y2 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (z1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (z2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_sub :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((((/\) :bool->bool->bool)
              ((((=) :real->real->bool)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_div :real->real->real)
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y2 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (z1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (x2 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (y1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (z1 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((real_sub :real->real->real)
                     (((real_sub :real->real->real)
                       (((real_sub :real->real->real)
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real) (x1 :real^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((real_mul :real->real->real)
                            (((($) :real^3->num->real) (y1 :real^3))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((($) :real^3->num->real) (z2 :real^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (x1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real) (y1 :real^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((($) :real^3->num->real) (z2 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (x2 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (y1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((($) :real^3->num->real) (z1 :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (x1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (y2 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (z1 :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_sub :real->real->real)
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real)
                             (((($) :real^3^3->num->real^3)
                               ((vector :(real^3)list->real^3^3)
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (x1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (y1 :real^3))
                                  (((CONS :real^3->(real^3)list->(real^3)list)
                                    (z1 :real^3)) (NIL :(real^3)list))))))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((((=) :real->real->bool)
               (((($) :real^3->num->real)
                 (((($) :real^3^3->num->real^3) (A :real^3^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_div :real->real->real)
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real) (x1 :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (y1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (z2 :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x1 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y2 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (z1 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_sub :real->real->real)
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (x2 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((real_mul :real->real->real)
                           (((($) :real^3->num->real) (y1 :real^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          (((($) :real^3->num->real) (z1 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real) (x1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real) (y2 :real^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         (((($) :real^3->num->real) (z1 :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real) (x1 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real) (y1 :real^3))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (z2 :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real) (x2 :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real) (y1 :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (z1 :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3)
                       ((vector :(real^3)list->real^3^3)
                        (((CONS :real^3->(real^3)list->(real^3)list)
                          (x1 :real^3))
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (y1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (z1 :real^3)) (NIL :(real^3)list))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((real_add :real->real->real)
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_sub :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3)
                              ((vector :(real^3)list->real^3^3)
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (x1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (y1 :real^3))
                                 (((CONS :real^3->(real^3)list->(real^3)list)
                                   (z1 :real^3)) (NIL :(real^3)list))))))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3)
                             ((vector :(real^3)list->real^3^3)
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (x1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (y1 :real^3))
                                (((CONS :real^3->(real^3)list->(real^3)list)
                                  (z1 :real^3)) (NIL :(real^3)list))))))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3)
                            ((vector :(real^3)list->real^3^3)
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (x1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (y1 :real^3))
                               (((CONS :real^3->(real^3)list->(real^3)list)
                                 (z1 :real^3)) (NIL :(real^3)list))))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3)
                           ((vector :(real^3)list->real^3^3)
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (x1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (y1 :real^3))
                              (((CONS :real^3->(real^3)list->(real^3)list)
                                (z1 :real^3)) (NIL :(real^3)list))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3)
                          ((vector :(real^3)list->real^3^3)
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (x1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (y1 :real^3))
                             (((CONS :real^3->(real^3)list->(real^3)list)
                               (z1 :real^3)) (NIL :(real^3)list))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3)
                         ((vector :(real^3)list->real^3^3)
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (x1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (y1 :real^3))
                            (((CONS :real^3->(real^3)list->(real^3)list)
                              (z1 :real^3)) (NIL :(real^3)list))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3)
                        ((vector :(real^3)list->real^3^3)
                         (((CONS :real^3->(real^3)list->(real^3)list)
                           (x1 :real^3))
                          (((CONS :real^3->(real^3)list->(real^3)list)
                            (y1 :real^3))
                           (((CONS :real^3->(real^3)list->(real^3)list)
                             (z1 :real^3)) (NIL :(real^3)list))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))))))) [sufficient3] by SIMP_TAC [LAMBDA_BETA; DIMINDEX_3; ARITH; VECTOR_3], hyp, sufficient4;
    A =
    (lambda m k.
         (det :real^3^3->real)
         (lambda i j.
              if j = k
              then (vector :(real)list->real^3) [x2$m; y2$m; z2$m]$i
              else (vector :(real^3)list->real^3^3) [x1; y1; z1]$i$j) /
         (det :real^3^3->real)
         ((vector :(real^3)list->real^3^3) [x1; y1; z1])) <=>
    A$1$1 =
    (x2$1 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$1 +
     x1$3 * y2$1 * z1$2 -
     x2$1 * y1$3 * z1$2 -
     x1$2 * y2$1 * z1$3 -
     x1$3 * y1$2 * z2$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$1$2 =
    (x1$1 * y2$1 * z1$3 +
     x2$1 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$1 -
     x1$1 * y1$3 * z2$1 -
     x2$1 * y1$1 * z1$3 -
     x1$3 * y2$1 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$1$3 =
    (x1$1 * y1$2 * z2$1 +
     x1$2 * y2$1 * z1$1 +
     x2$1 * y1$1 * z1$2 -
     x1$1 * y2$1 * z1$2 -
     x1$2 * y1$1 * z2$1 -
     x2$1 * y1$2 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$2$1 =
    (x2$2 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$2 +
     x1$3 * y2$2 * z1$2 -
     x2$2 * y1$3 * z1$2 -
     x1$2 * y2$2 * z1$3 -
     x1$3 * y1$2 * z2$2) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$2$2 =
    (x1$1 * y2$2 * z1$3 +
     x2$2 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$2 -
     x1$1 * y1$3 * z2$2 -
     x2$2 * y1$1 * z1$3 -
     x1$3 * y2$2 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$2$3 =
    (x1$1 * y1$2 * z2$2 +
     x1$2 * y2$2 * z1$1 +
     x2$2 * y1$1 * z1$2 -
     x1$1 * y2$2 * z1$2 -
     x1$2 * y1$1 * z2$2 -
     x2$2 * y1$2 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$3$1 =
    (x2$3 * y1$2 * z1$3 +
     x1$2 * y1$3 * z2$3 +
     x1$3 * y2$3 * z1$2 -
     x2$3 * y1$3 * z1$2 -
     x1$2 * y2$3 * z1$3 -
     x1$3 * y1$2 * z2$3) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$3$2 =
    (x1$1 * y2$3 * z1$3 +
     x2$3 * y1$3 * z1$1 +
     x1$3 * y1$1 * z2$3 -
     x1$1 * y1$3 * z2$3 -
     x2$3 * y1$1 * z1$3 -
     x1$3 * y2$3 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) /\
    A$3$3 =
    (x1$1 * y1$2 * z2$3 +
     x1$2 * y2$3 * z1$1 +
     x2$3 * y1$1 * z1$2 -
     x1$1 * y2$3 * z1$2 -
     x1$2 * y1$1 * z2$3 -
     x2$3 * y1$2 * z1$1) /
    (det :real^3^3->real) ((vector :(real^3)list->real^3^3) [x1; y1; z1]) [sufficient2] by REWRITE_TAC [DET_3; CART_EQ], sufficient3;
  qed by ASM_SIMP_TAC [MATRIX_BY_CRAMER_LEMMA], hyp, sufficient2;
qed by CONV_TAC let_CONV, sufficient;
|miz}));;

let CONGRUENT_EDGES_TAC edges =
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REWRITE_TAC[IMP_IMP] THEN
  REWRITE_TAC[edges] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM SEGMENT_CONVEX_HULL] THEN
  MATCH_MP_TAC CONGRUENT_SEGMENTS THEN REWRITE_TAC[DIST_EQ] THEN
  REWRITE_TAC[dist; NORM_POW_2] THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_SUB_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VECTOR3_DOT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_EQ_CONV) THEN
  REWRITE_TAC[];;

let CONGRUENT_FACES_TAC facets =
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REWRITE_TAC[IMP_IMP] THEN
  REWRITE_TAC[facets] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
        let t1 = rand(lhand w) and t2 = rand(rand w) in
        let (x1,y1,z1) = three_adjacent_points (dest_setenum t1)
        and (x2,y2,z2) = three_adjacent_points (dest_setenum t2) in
        let th1 = SPECL [`A:real^3^3`;x1;y1;z1;x2;y2;z2] MATRIX_BY_CRAMER in
        let th2 = REWRITE_RULE[VECTOR_3; DET_3] th1 in
        let th3 = CONV_RULE (DEPTH_CONV REAL_RAT5_MUL_CONV) th2 in
        let th4 = CONV_RULE (DEPTH_CONV
         (REAL_RAT5_ADD_CONV ORELSEC REAL_RAT5_SUB_CONV)) th3 in
        let th5 = CONV_RULE let_CONV th4 in
        let th6 = CONV_RULE(ONCE_DEPTH_CONV REAL_RAT5_DIV_CONV) th5 in
        let th7 = CONV_RULE(ONCE_DEPTH_CONV REAL_RAT5_EQ_CONV) th6 in
        let th8 = MP th7 (EQT_ELIM(REWRITE_CONV[] (lhand(concl th7)))) in
        let tms = map rhs (conjuncts(rand(concl th8))) in
        let matt = mk_33matrix tms in
        MATCH_MP_TAC CONGRUENT_SIMPLE THEN EXISTS_TAC matt THEN CONJ_TAC THENL
         [REWRITE_TAC[ORTHOGONAL_MATRIX; CART_EQ] THEN
          SIMP_TAC[transp; LAMBDA_BETA; matrix_mul; mat] THEN
          REWRITE_TAC[DIMINDEX_3; SUM_3; FORALL_3; VECTOR_3; ARITH] THEN
          CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_MUL_CONV) THEN
          CONV_TAC(DEPTH_CONV REAL_RAT5_ADD_CONV) THEN
          CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_EQ_CONV) THEN
          REWRITE_TAC[] THEN NO_TAC;
          REWRITE_TAC[IMAGE_CLAUSES; MATRIX_VECTOR_MUL_3] THEN
          CONV_TAC(ONCE_DEPTH_CONV REAL_RAT5_MUL_CONV) THEN
          CONV_TAC(DEPTH_CONV REAL_RAT5_ADD_CONV) THEN
          REWRITE_TAC[INSERT_AC]]);;

let TETRAHEDRON_CONGRUENT_EDGES = Miz3_inline.prove
 (`!e1 e2. e1 face_of std_tetrahedron /\ aff_dim e1 = &1 /\
           e2 face_of std_tetrahedron /\ aff_dim e2 = &1
           ==> e1 congruent e2`,
  ("@binding:100/platonic.ml:2121:4:TETRAHEDRON_CONGRUENT_EDGES:0", {miz|forall e1 e2.
    e1 face_of std_tetrahedron /\
    aff_dim e1 = &1 /\
    e2 face_of std_tetrahedron /\
    aff_dim e2 = &1
    ==> e1 congruent e2 by CONGRUENT_EDGES_TAC TETRAHEDRON_EDGES;
|miz}));;

let TETRAHEDRON_CONGRUENT_FACETS = Miz3_inline.prove
 (`!f1 f2. f1 face_of std_tetrahedron /\ aff_dim f1 = &2 /\
           f2 face_of std_tetrahedron /\ aff_dim f2 = &2
           ==> f1 congruent f2`,
  ("@binding:100/platonic.ml:2127:4:TETRAHEDRON_CONGRUENT_FACETS:0", {miz|forall f1 f2.
    f1 face_of std_tetrahedron /\
    aff_dim f1 = &2 /\
    f2 face_of std_tetrahedron /\
    aff_dim f2 = &2
    ==> f1 congruent f2 by CONGRUENT_FACES_TAC TETRAHEDRON_FACETS;
|miz}));;

let CUBE_CONGRUENT_EDGES = Miz3_inline.prove
 (`!e1 e2. e1 face_of std_cube /\ aff_dim e1 = &1 /\
           e2 face_of std_cube /\ aff_dim e2 = &1
           ==> e1 congruent e2`,
  ("@binding:100/platonic.ml:2133:4:CUBE_CONGRUENT_EDGES:0", {miz|forall e1 e2.
    e1 face_of std_cube /\
    aff_dim e1 = &1 /\
    e2 face_of std_cube /\
    aff_dim e2 = &1
    ==> e1 congruent e2 by CONGRUENT_EDGES_TAC CUBE_EDGES;
|miz}));;

let CUBE_CONGRUENT_FACETS = Miz3_inline.prove
 (`!f1 f2. f1 face_of std_cube /\ aff_dim f1 = &2 /\
           f2 face_of std_cube /\ aff_dim f2 = &2
           ==> f1 congruent f2`,
  ("@binding:100/platonic.ml:2139:4:CUBE_CONGRUENT_FACETS:0", {miz|!f1 f2.
    f1 face_of std_cube /\
    aff_dim f1 = (int_of_num 2) /\
    f2 face_of std_cube /\
    aff_dim f2 = (int_of_num 2)
    ==> f1 congruent f2 [1] by CONGRUENT_FACES_TAC CUBE_FACETS;
|miz}));;

let OCTAHEDRON_CONGRUENT_EDGES = Miz3_inline.prove
 (`!e1 e2. e1 face_of std_octahedron /\ aff_dim e1 = &1 /\
           e2 face_of std_octahedron /\ aff_dim e2 = &1
           ==> e1 congruent e2`,
  ("@binding:100/platonic.ml:2145:4:OCTAHEDRON_CONGRUENT_EDGES:0", {miz|forall e1 e2.
    e1 face_of std_octahedron /\
    aff_dim e1 = &1 /\
    e2 face_of std_octahedron /\
    aff_dim e2 = &1
    ==> e1 congruent e2 by CONGRUENT_EDGES_TAC OCTAHEDRON_EDGES;
|miz}));;

let OCTAHEDRON_CONGRUENT_FACETS = Miz3_inline.prove
 (`!f1 f2. f1 face_of std_octahedron /\ aff_dim f1 = &2 /\
           f2 face_of std_octahedron /\ aff_dim f2 = &2
           ==> f1 congruent f2`,
  ("@binding:100/platonic.ml:2151:4:OCTAHEDRON_CONGRUENT_FACETS:0", {miz|!f1 f2.
    f1 face_of std_octahedron /\
    aff_dim f1 = (int_of_num 2) /\
    f2 face_of std_octahedron /\
    aff_dim f2 = (int_of_num 2)
    ==> f1 congruent f2 [1] by CONGRUENT_FACES_TAC OCTAHEDRON_FACETS;
|miz}));;

let DODECAHEDRON_CONGRUENT_EDGES = Miz3_inline.prove
 (`!e1 e2. e1 face_of std_dodecahedron /\ aff_dim e1 = &1 /\
           e2 face_of std_dodecahedron /\ aff_dim e2 = &1
           ==> e1 congruent e2`,
  ("@binding:100/platonic.ml:2157:4:DODECAHEDRON_CONGRUENT_EDGES:0", {miz|!e1 e2.
    e1 face_of std_dodecahedron /\
    aff_dim e1 = (int_of_num 1) /\
    e2 face_of std_dodecahedron /\
    aff_dim e2 = (int_of_num 1)
    ==> e1 congruent e2 [1] by CONGRUENT_EDGES_TAC DODECAHEDRON_EDGES;
|miz}));;

let DODECAHEDRON_CONGRUENT_FACETS = Miz3_inline.prove
 (`!f1 f2. f1 face_of std_dodecahedron /\ aff_dim f1 = &2 /\
           f2 face_of std_dodecahedron /\ aff_dim f2 = &2
           ==> f1 congruent f2`,
  ("@binding:100/platonic.ml:2163:4:DODECAHEDRON_CONGRUENT_FACETS:0", {miz|!f1 f2.
    f1 face_of std_dodecahedron /\
    aff_dim f1 = (int_of_num 2) /\
    f2 face_of std_dodecahedron /\
    aff_dim f2 = (int_of_num 2)
    ==> f1 congruent f2 [1] by CONGRUENT_FACES_TAC DODECAHEDRON_FACETS;
|miz}));;

let ICOSAHEDRON_CONGRUENT_EDGES = Miz3_inline.prove
 (`!e1 e2. e1 face_of std_icosahedron /\ aff_dim e1 = &1 /\
           e2 face_of std_icosahedron /\ aff_dim e2 = &1
           ==> e1 congruent e2`,
  ("@binding:100/platonic.ml:2169:4:ICOSAHEDRON_CONGRUENT_EDGES:0", {miz|!e1 e2.
    e1 face_of std_icosahedron /\
    aff_dim e1 = (int_of_num 1) /\
    e2 face_of std_icosahedron /\
    aff_dim e2 = (int_of_num 1)
    ==> e1 congruent e2 [1] by CONGRUENT_EDGES_TAC ICOSAHEDRON_EDGES;
|miz}));;

let ICOSAHEDRON_CONGRUENT_FACETS = prove
 (`!f1 f2. f1 face_of std_icosahedron /\ aff_dim f1 = &2 /\
           f2 face_of std_icosahedron /\ aff_dim f2 = &2
           ==> f1 congruent f2`,
  CONGRUENT_FACES_TAC ICOSAHEDRON_FACETS);;

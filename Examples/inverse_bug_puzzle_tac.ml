(* ========================================================================= *)
(*                (c) Copyright, Bill Richter 2013                           *)
(*          Distributed under the same license as HOL Light                  *)
(*                                                                           *)
(* Proof of the Bug Puzzle conjecture of the HOL Light tutorial: Any two     *)
(* triples of points in the plane with the same oriented area can be         *)
(* connected in 5 moves or less (FivemovesOrLess).  Much of the code is      *)
(* due to John Harrison: a proof (NOTENOUGH_4) showing this is the best      *)
(* possible result; an early version of Noncollinear_2Span; the              *)
(* definition of move, which defines a closed subset                         *)
(*       {(A,B,C,A',B',C') | move (A,B,C) (A',B',C')} of R^6 x R^6,          *)
(* i.e. the zero set of a continuous function; FivemovesOrLess_STRONG,       *)
(* which handles the degenerate case (collinear or non-distinct triples),    *)
(* giving a satisfying answer using this "closed" definition of move.        *)
(*                                                                           *)
(* The mathematical proofs are essentially due to Tom Hales.  The code       *)
(* tries to mix declarative and procedural proof styles, using ideas due     *)
(* to John Harrison (section 12.1 "Towards more readable proofs" of the      *)
(* HOL Light tutorial), Freek Wiedijk (arxiv.org/pdf/1201.3601 "A            *)
(* Synthesis of the Procedural and Declarative Styles of Interactive         *)
(* Theorem Proving"), Marco Maggesi, who wrote the tactic constructs         *)
(* INTRO_TAC & HYP, which goes well with the older SUBGOAL_TAC, and Petros   *)
(* Papapanagiotou, coauthor of IsabelleLight, who wrote BuildExist below, a  *)
(* a crucial part of consider.                                               *)
(* ========================================================================= *)

needs "Multivariate/determinants.ml";;

new_type_abbrev("triple",`:real^2#real^2#real^2`);;

let so = fun tac -> FIRST_ASSUM MP_TAC THEN tac;;

let BuildExist x t =
  let try_type tp tm =
    try inst (type_match (type_of tm) tp []) tm
    with Failure _ -> tm in

  (* Check if two variables match allowing only type instantiations: *)
  let vars_match tm1 tm2 =
    let inst = try term_match [] tm1 tm2 with Failure _ -> [],[tm2,tm1],[] in
      match inst with
        [],[],_ -> tm2
      | _  -> failwith "vars_match: no match" in

  (* Find the type of a matching variable in t. *)
  let tp = try type_of (tryfind (vars_match x) (frees t))
  with Failure _ ->
  warn true ("BuildExist: `" ^ string_of_term x ^ "` not be found in
  `" ^ string_of_term t ^ "`") ;
  type_of x in
  (* Try to force x to type tp. *)
  let x' = try_type tp x in
  mk_exists (x',t);;

let consider vars_SuchThat t prfs lab =
  (* Functions ident and parse_using borrowed from HYP in tactics.ml *)
  let ident = function
      Ident s::rest when isalnum s -> s,rest
    | _ -> raise Noparse in
  let parse_using = many ident in
  let rec findSuchThat = function
      n -> if String.sub vars_SuchThat n 9 = "such that" then n
      else findSuchThat (n + 1) in
  let n = findSuchThat 1 in
  let vars = String.sub vars_SuchThat 0 (n - 1) in
  let xl = map parse_term ((fst o parse_using o lex o explode) vars) in
  let tm = itlist BuildExist xl t in
  match prfs with
    p::ps -> (warn (ps <> []) "consider: additional subproofs ignored";
    SUBGOAL_THEN tm (DESTRUCT_TAC ("@" ^ vars ^ "." ^ lab))
    THENL [p; ALL_TAC])
  | [] -> failwith "consider: no subproof given";;

let cases sDestruct disjthm tac =
  SUBGOAL_TAC "" disjthm tac THEN FIRST_X_ASSUM
  (DESTRUCT_TAC sDestruct);;

let raa lab t tac = SUBGOAL_THEN (mk_imp(t, `F`)) (LABEL_TAC lab) THENL
  [INTRO_TAC lab; tac];;

let VEC2_TAC =
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FORALL_2; SUM_2; DIMINDEX_2; VECTOR_2;
           vector_add; vec; dot; orthogonal; basis;
           vector_neg; vector_sub; vector_mul; ARITH] THEN
  CONV_TAC REAL_RING;;

let COLLINEAR_3_2Dzero = Miz3_inline.prove
 (`!y z:real^2. collinear{vec 0,y,z} <=>
                  z$1 * y$2 = y$1 * z$2`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:87:4:COLLINEAR_3_2Dzero:0", {miz|!(y:real^2) z. (collinear {vec 0, y, z} <=> z$1 * y$2 = y$1 * z$2) by (REWRITE_TAC [COLLINEAR_3_2D] THEN VEC2_TAC);
|miz}));;

let Noncollinear_3ImpliesDistinct = Miz3_inline.prove
  (`~collinear {a,b,c}  ==>  ~(a = b) /\ ~(a = c) /\ ~(b = c)`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:92:4:Noncollinear_3ImpliesDistinct:0", {miz|parameter a b c be real^?353590;
~collinear {a, b, c} ==> ~(a = b) /\ ~(a = c) /\ ~(b = c) by MESON_TAC [COLLINEAR_BETWEEN_CASES; BETWEEN_REFL];
|miz}));;

let collinearSymmetry = Miz3_inline.prove
(`collinear {A,B,C}
         ==> collinear {A,C,B} /\ collinear {B,A,C} /\
             collinear {B,C,A} /\ collinear {C,A,B} /\ collinear {C,B,A}`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:96:4:collinearSymmetry:0", {miz|parameter C B A be real^?353745;
collinear {A, B, C}
==> collinear {A, C, B} /\
    collinear {B, A, C} /\
    collinear {B, C, A} /\
    collinear {C, A, B} /\
    collinear {C, B, A} by MESON_TAC
  [SET_RULE
     `{A,C,B} SUBSET {A,B,C} /\  {B,A,C} SUBSET {A,B,C} /\
  {B,C,A} SUBSET {A,B,C} /\  {C,A,B} SUBSET {A,B,C} /\  {C,B,A} SUBSET {A,B,C}`;
  COLLINEAR_SUBSET];
|miz}));;

let Noncollinear_2Span = Miz3_inline.prove
 (`!u v w:real^2. ~collinear  {vec 0,v,w} ==> ? s t. s % v + t % w = u`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:104:4:Noncollinear_2Span:0", {miz|!(u:real^2) (v:real^2) (w:real^2).
    ~(collinear:(real^2->bool)->bool)
     {(vec:num->real^2) 0, (v:real^2), (w:real^2)}
    ==> (?(s:real) (t:real).
             (vector_add:real^2->real^2->real^2)
             ((s:real) % (v:real^2))
             ((t:real) % (w:real^2)) =
             (u:real^2)) [1]
proof
  !(v:real^2) (w:real^2) (u:real^2).
      ~(collinear:(real^2->bool)->bool)
       {(vec:num->real^2) 0, (v:real^2), (w:real^2)}
      ==> (?(s:real) (t:real).
               (vector_add:real^2->real^2->real^2)
               ((s:real) % (v:real^2))
               ((t:real) % (w:real^2)) =
               (u:real^2)) [2]
  proof
    let v w u be real^2;
    assume ~(collinear:(real^2->bool)->bool)
            {(vec:num->real^2) 0, (v:real^2), (w:real^2)} [3];
    ~((real_sub:real->real->real)
    ((real_mul:real->real->real) ((v:real^2)$1) ((w:real^2)$2))
    ((real_mul:real->real->real) ((w:real^2)$1) ((v:real^2)$2)) =
    (real_of_num:num->real)0)
    ==> (?(s:real) (t:real).
    (vector_add:real^2->real^2->real^2) ((s:real) % (v:real^2))
    ((t:real) % (w:real^2)) =
    (u:real^2)) [4]
    proof
      assume ~((real_sub:real->real->real)
               ((real_mul:real->real->real) ((v:real^2)$1)
               ((w:real^2)$2))
               ((real_mul:real->real->real) ((w:real^2)$1)
               ((v:real^2)$2)) =
               (real_of_num:num->real)0) [5];
      !(M:real^2^2).
          (M:real^2^2) =
          (transp:real^2^2->real^2^2)
          ((vector:(real^2)list->real^2^2) [(v:real^2); (w:real^2)])
          ==> (?(s:real) (t:real).
                   (vector_add:real^2->real^2->real^2)
                   ((s:real) % (v:real^2))
                   ((t:real) % (w:real^2)) =
                   (u:real^2)) [6]
      proof
        let M be real^2^2;
        assume (M:real^2^2) =
               (transp:real^2^2->real^2^2)
               ((vector:(real^2)list->real^2^2)
               [(v:real^2); (w:real^2)]) [7];
        ~((det:real^2^2->real) (M:real^2^2) = (real_of_num:num->real)0) /\
        (!(x:real^2).
             (matrix_vector_mul:real^2^2->real^2->real^2) (M:real^2^2)
             (x:real^2)$
             1 =
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((v:real^2)$1)
             ((x:real^2)$1))
             ((real_mul:real->real->real) ((w:real^2)$1)
             ((x:real^2)$2)) /\
             (matrix_vector_mul:real^2^2->real^2->real^2) (M:real^2^2)
             (x:real^2)$
             2 =
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((v:real^2)$2)
             ((x:real^2)$1))
             ((real_mul:real->real->real) ((w:real^2)$2)
             ((x:real^2)$2)))
        ==> (?(s:real) (t:real).
                 (vector_add:real^2->real^2->real^2)
                 ((s:real) % (v:real^2))
                 ((t:real) % (w:real^2)) =
                 (u:real^2)) [8]
        proof
          assume ~((det:real^2^2->real) (M:real^2^2) =
                   (real_of_num:num->real)0) /\
                 (!(x:real^2).
                      (matrix_vector_mul:real^2^2->real^2->real^2)
                      (M:real^2^2)
                      (x:real^2)$
                      1 =
                      (real_add:real->real->real)
                      ((real_mul:real->real->real) ((v:real^2)$1)
                      ((x:real^2)$1))
                      ((real_mul:real->real->real) ((w:real^2)$1)
                      ((x:real^2)$2)) /\
                      (matrix_vector_mul:real^2^2->real^2->real^2)
                      (M:real^2^2)
                      (x:real^2)$
                      2 =
                      (real_add:real->real->real)
                      ((real_mul:real->real->real) ((v:real^2)$2)
                      ((x:real^2)$1))
                      ((real_mul:real->real->real) ((w:real^2)$2)
                      ((x:real^2)$2))) [9];
          !(x:real^2).
              (matrix_vector_mul:real^2^2->real^2->real^2) (M:real^2^2)
              (x:real^2) =
              (u:real^2)
              ==> (?(s:real) (t:real).
                       (vector_add:real^2->real^2->real^2)
                       ((s:real) % (v:real^2))
                       ((t:real) % (w:real^2)) =
                       (u:real^2)) [10]
          proof
            let x be real^2;
            assume (matrix_vector_mul:real^2^2->real^2->real^2)
                   (M:real^2^2)
                   (x:real^2) =
                   (u:real^2) [11];
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((x:real^2)$1) ((v:real^2)$1))
            ((real_mul:real->real->real) ((x:real^2)$2) ((w:real^2)$1)) =
            (u:real^2)$1 /\
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((x:real^2)$1) ((v:real^2)$2))
            ((real_mul:real->real->real) ((x:real^2)$2) ((w:real^2)$2)) =
            (u:real^2)$2
            ==> (vector_add:real^2->real^2->real^2)
                ((x:real^2)$1 % (v:real^2))
                ((x:real^2)$2 % (w:real^2)) =
                (u:real^2) [12]
            proof
              assume (real_add:real->real->real)
                     ((real_mul:real->real->real) ((x:real^2)$1)
                     ((v:real^2)$1))
                     ((real_mul:real->real->real) ((x:real^2)$2)
                     ((w:real^2)$1)) =
                     (u:real^2)$1 /\
                     (real_add:real->real->real)
                     ((real_mul:real->real->real) ((x:real^2)$1)
                     ((v:real^2)$2))
                     ((real_mul:real->real->real) ((x:real^2)$2)
                     ((w:real^2)$2)) =
                     (u:real^2)$2 [13];
            qed by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "Mexists"; "MatMult"; "xDef"; ""] (so
  (SIMP_TAC
     [CART_EQ;
     LAMBDA_BETA;
     FORALL_2;
     SUM_2;
     DIMINDEX_2;
     VECTOR_2;
     vector_add;
     vector_mul;
     ARITH])),3,5,7,9,11,13;
            (vector_add:real^2->real^2->real^2)
            ((x:real^2)$1 % (v:real^2))
            ((x:real^2)$2 % (w:real^2)) =
            (u:real^2) [14] by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "Mexists"; "MatMult"; "xDef"] 1 (SUBGOAL_TAC ""
  (parse_term
     "(x:real^2)$1 * (v:real^2)$1 + (x:real^2)$2 * (w:real^2)$1 = (u:real^2)$1  /\\\n  x$1 * v$2 + x$2 * w$2 = u$2")
  [HYP MESON_TAC "MatMult xDef" [REAL_MUL_SYM]]),3,5,7,9,11,12;
          qed
            by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "Mexists"; "MatMult"; "xDef"] 1 (MAP_EVERY EXISTS_TAC [parse_term "(x:real^2)$1"; parse_term "(x:real^2)$2"]),3,5,7,9,11,14;
        qed
          by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "Mexists"; "MatMult"] 1 (exec_tactic "consider \"x such that\" (parse_term \"(M:real^2^2) ** (x:real^2) = u\")\n  [so\n     (MESON_TAC\n        [ARITH_RULE (parse_term \"~(r < n)  /\\\\  r <= MIN n n  ==>  r = n\");\n        DET_EQ_0_RANK;\n        RANK_BOUND;\n        MATRIX_FULL_LINEAR_EQUATIONS])] \"xDef\""),3,5,7,9,10;
      qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "Mexists"] 1 (SUBGOAL_TAC "MatMult"
  (parse_term
     "~(det (M:real^2^2) = &0) /\\\n  (! x. (M ** x)$1 = (v:real^2)$1 * x$1 + (w:real^2)$1 * x$2  /\\\n  (M ** x)$2 = v$2 * x$1 + w$2 * x$2)")
  [then_
     (HYP SIMP_TAC "H1' Mexists"
        [matrix_vector_mul;
        DIMINDEX_2;
        SUM_2;
        TRANSP_COMPONENT;
        VECTOR_2;
        LAMBDA_BETA;
        ARITH;
        CART_EQ;
        FORALL_2;
        DET_2]) VEC2_TAC]),3,5,7,8;
    qed
      by MIZ3_HOL_BRANCHES ["H1"; "H1'"] 1 (exec_tactic "consider \"M such that\"\n  (parse_term \"M = transp(vector[v:real^2;w:real^2]):real^2^2\")\n  [MESON_TAC []] \"Mexists\""),3,5,6;
  qed by MIZ3_HOL_BRANCHES ["H1"] 1 (SUBGOAL_TAC "H1'"
  (parse_term "~(v$1 * w$2 - (w:real^2)$1 * (v:real^2)$2 = &0)")
  [HYP MESON_TAC "H1" [COLLINEAR_3_2Dzero; REAL_SUB_0]]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!u v w; H1"),2;
|miz}));;

let oriented_area = new_definition
  `oriented_area (a:real^2,b:real^2,c:real^2) =
  ((b$1 - a$1) * (c$2 - a$2) - (c$1 - a$1) * (b$2 - a$2)) / &2`;;

let oriented_areaSymmetry = Miz3_inline.prove
 (`oriented_area (A,B,C) = oriented_area(A',B',C')  ==>
  oriented_area (B,C,A) = oriented_area (B',C',A')  /\
  oriented_area (C,A,B) = oriented_area (C',A',B')  /\
  oriented_area (A,C,B) = oriented_area (A',C',B')  /\
  oriented_area (B,A,C) = oriented_area (B',A',C')  /\
  oriented_area (C,B,A) = oriented_area (C',B',A')`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:128:4:oriented_areaSymmetry:0", {miz|parameter C B A C' B' A' be real^2;
oriented_area (A,B,C) = oriented_area (A',B',C')
==> oriented_area (B,C,A) = oriented_area (B',C',A') /\
    oriented_area (C,A,B) = oriented_area (C',A',B') /\
    oriented_area (A,C,B) = oriented_area (A',C',B') /\
    oriented_area (B,A,C) = oriented_area (B',A',C') /\
    oriented_area (C,B,A) = oriented_area (C',B',A') by (REWRITE_TAC [oriented_area] THEN VEC2_TAC);
|miz}));;

let move = new_definition
  `!A B C A' B' C':real^2. move (A,B,C) (A',B',C') <=>
  (B = B' /\ C = C' /\ collinear {vec 0,C - B,A' - A} \/
  A = A' /\ C = C' /\ collinear {vec 0,C - A,B' - B} \/
  A = A' /\ B = B' /\ collinear {vec 0,B - A,C' - C})`;;

let moveInvariant = Miz3_inline.prove
  (`!p p'. move p p' ==> oriented_area p = oriented_area p'`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:143:4:moveInvariant:0", {miz|forall p p'. move p p' ==> oriented_area p = oriented_area p' by (REWRITE_TAC
  [FORALL_PAIR_THM; move; oriented_area; COLLINEAR_LEMMA; vector_mul] THEN VEC2_TAC);
|miz}));;

let reachable = new_definition
  `!p p'.
  reachable p p' <=> ?n. ?s.
  s 0 = p /\ s n = p' /\
  (!m. 0 <= m /\ m < n ==> move (s m) (s (SUC m)))`;;

let reachableN = new_definition
  `!p p'. !n.
  reachableN p p' n <=> ?s.
  s 0 = p /\ s n = p' /\
  (!m. 0 <= m /\ m < n ==> move (s m) (s (SUC m)))`;;

let ReachLemma = Miz3_inline.prove
 (`!p p'. reachable p p'  <=>  ?n.  reachableN p p' n`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:159:4:ReachLemma:0", {miz|forall p p'. reachable p p' <=> (exists n. reachableN p p' n) by REWRITE_TAC [reachable; reachableN];
|miz}));;

let reachableN_CLAUSES = Miz3_inline.prove
 (`! p p'. (reachableN p p' 0  <=>  p = p') /\
  ! n. reachableN p p' (SUC n)  <=>  ? q. reachableN p q n  /\ move q p'`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:163:4:reachableN_CLAUSES:0", {miz|!(p:real^2#real^2#real^2) (p':real^2#real^2#real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    0 =
    (p:real^2#real^2#real^2) =
    (p':real^2#real^2#real^2) /\
    (!(n:num).
         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         (p:real^2#real^2#real^2)
         (p':real^2#real^2#real^2)
         ((SUC:num->num) (n:num)) =
         (?(q:real^2#real^2#real^2).
              (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
              (p:real^2#real^2#real^2)
              (q:real^2#real^2#real^2)
              (n:num) /\
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              (q:real^2#real^2#real^2)
              (p':real^2#real^2#real^2))) [1]
proof
  let p p' be real^2#real^2#real^2;
  !(s0:num->real^2#real^2#real^2).
      (s0:num->real^2#real^2#real^2) =
      (\(m:num). (p':real^2#real^2#real^2))
      ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
          (p:real^2#real^2#real^2)
          (p':real^2#real^2#real^2)
          0 =
          (p:real^2#real^2#real^2) =
          (p':real^2#real^2#real^2) /\
          (!(n:num).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               (p:real^2#real^2#real^2)
               (p':real^2#real^2#real^2)
               ((SUC:num->num) (n:num)) =
               (?(q:real^2#real^2#real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    (p:real^2#real^2#real^2)
                    (q:real^2#real^2#real^2)
                    (n:num) /\
                    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                    (q:real^2#real^2#real^2)
                    (p':real^2#real^2#real^2))) [2]
  proof
    let s0 be num->real^2#real^2#real^2;
    assume (s0:num->real^2#real^2#real^2) =
           (\(m:num). (p':real^2#real^2#real^2)) [3];
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    0 =
    (p:real^2#real^2#real^2) =
    (p':real^2#real^2#real^2)
    ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    0 =
    (p:real^2#real^2#real^2) =
    (p':real^2#real^2#real^2) /\
    (!(n:num).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    ((SUC:num->num) (n:num)) =
    (?(q:real^2#real^2#real^2).
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        (p:real^2#real^2#real^2)
        (q:real^2#real^2#real^2)
        (n:num) /\
        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
        (q:real^2#real^2#real^2)
        (p':real^2#real^2#real^2))) [4]
    proof
      assume (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             (p:real^2#real^2#real^2)
             (p':real^2#real^2#real^2)
             0 =
             (p:real^2#real^2#real^2) =
             (p':real^2#real^2#real^2) [5];
      (!(n:num).
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           (p:real^2#real^2#real^2)
           (p':real^2#real^2#real^2)
           ((SUC:num->num) (n:num))
           ==> (?(q:real^2#real^2#real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    (p:real^2#real^2#real^2)
                    (q:real^2#real^2#real^2)
                    (n:num) /\
                    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                    (q:real^2#real^2#real^2)
                    (p':real^2#real^2#real^2)))
      ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
          (p:real^2#real^2#real^2)
          (p':real^2#real^2#real^2)
          0 =
          (p:real^2#real^2#real^2) =
          (p':real^2#real^2#real^2) /\
          (!(n:num).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               (p:real^2#real^2#real^2)
               (p':real^2#real^2#real^2)
               ((SUC:num->num) (n:num)) =
               (?(q:real^2#real^2#real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    (p:real^2#real^2#real^2)
                    (q:real^2#real^2#real^2)
                    (n:num) /\
                    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                    (q:real^2#real^2#real^2)
                    (p':real^2#real^2#real^2))) [6]
      proof
        assume !(n:num).
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   (p:real^2#real^2#real^2)
                   (p':real^2#real^2#real^2)
                   ((SUC:num->num) (n:num))
                   ==> (?(q:real^2#real^2#real^2).
                            (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                            (p:real^2#real^2#real^2)
                            (q:real^2#real^2#real^2)
                            (n:num) /\
                            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                            (q:real^2#real^2#real^2)
                            (p':real^2#real^2#real^2)) [7];
        (!(n:num).
             (?(q:real^2#real^2#real^2).
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  (p:real^2#real^2#real^2)
                  (q:real^2#real^2#real^2)
                  (n:num) /\
                  (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                  (q:real^2#real^2#real^2)
                  (p':real^2#real^2#real^2))
             ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                 (p:real^2#real^2#real^2)
                 (p':real^2#real^2#real^2)
                 ((SUC:num->num) (n:num)))
        ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
            (p:real^2#real^2#real^2)
            (p':real^2#real^2#real^2)
            0 =
            (p:real^2#real^2#real^2) =
            (p':real^2#real^2#real^2) /\
            (!(n:num).
                 (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                 (p:real^2#real^2#real^2)
                 (p':real^2#real^2#real^2)
                 ((SUC:num->num) (n:num)) =
                 (?(q:real^2#real^2#real^2).
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      (p:real^2#real^2#real^2)
                      (q:real^2#real^2#real^2)
                      (n:num) /\
                      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                      (q:real^2#real^2#real^2)
                      (p':real^2#real^2#real^2))) [8]
        proof
          assume !(n:num).
                     (?(q:real^2#real^2#real^2).
                          (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                          (p:real^2#real^2#real^2)
                          (q:real^2#real^2#real^2)
                          (n:num) /\
                          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                          (q:real^2#real^2#real^2)
                          (p':real^2#real^2#real^2))
                     ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         (p:real^2#real^2#real^2)
                         (p':real^2#real^2#real^2)
                         ((SUC:num->num) (n:num)) [9];
        qed
          by MIZ3_HOL_CONTEXT ["s0exists"; "0CLAUSE"; "Imp1"; "Imp2"] (HYP MESON_TAC "0CLAUSE Imp1 Imp2" []),3,5,7,9;
      qed
        by MIZ3_HOL_BRANCHES ["s0exists"; "0CLAUSE"; "Imp1"] 1 (exec_tactic "SUBGOAL_TAC \"Imp2\"\n  (parse_term\n     \"!n. (? q. reachableN p q n  /\\\\ move q p')  ==>  reachableN p p' (SUC n)\")\n  [then_\n     (then_\n        (then_\n           (then_\n              (then_\n                 (then_ (INTRO_TAC \"!n\")\n                    (REWRITE_TAC [IMP_CONJ; LEFT_IMP_EXISTS_THM]))\n                 (INTRO_TAC \"!q; nReach; move_qp'\"))\n              (consider \"s such that\"\n                 (parse_term\n                    \"s 0 = p /\\\\ s n = q /\\\\ !m. m < n ==> move (s m) (s (SUC m))\")\n                 [HYP MESON_TAC \"nReach\" [reachableN; LT; LE_0]] \"sDef\"))\n           (REWRITE_TAC [reachableN; LT; LE_0]))\n        (EXISTS_TAC (parse_term \"\\\\m. if m < SUC n then s m else p':triple\")))\n     (HYP MESON_TAC \"sDef move_qp'\" [LT_0; LT_REFL; LT; LT_SUC])]"),3,5,7,8;
    qed
      by MIZ3_HOL_BRANCHES ["s0exists"; "0CLAUSE"] 1 (exec_tactic "SUBGOAL_TAC \"Imp1\"\n  (parse_term\n     \"! n. reachableN p p' (SUC n)  ==>  ? q. reachableN p q n  /\\\\ move q p'\")\n  [then_\n     (then_\n        (then_ (INTRO_TAC \"!n; H1\")\n           (consider \"s such that\"\n              (parse_term\n                 \"s 0 = p /\\\\ s (SUC n) = p' /\\\\ !m. m < SUC n ==> move (s m) (s (SUC m))\")\n              [HYP MESON_TAC \"H1\" [LE_0; reachableN]] \"sDef\"))\n        (consider \"q such that\" (parse_term \"q:triple = s n\") [MESON_TAC []]\n           \"qDef\")) (HYP MESON_TAC \"sDef qDef\" [LE_0; reachableN; LT])]"),3,5,6;
  qed by MIZ3_HOL_BRANCHES ["s0exists"] 1 (SUBGOAL_TAC "0CLAUSE" (parse_term "reachableN p p' 0  <=>  p = p'")
  [HYP MESON_TAC "s0exists" [LE_0; reachableN; LT]]),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "consider \"s0 such that\" (parse_term \"s0 =  \\\\m:num. p':triple\")\n  [MESON_TAC []] \"s0exists\""),2;
|miz}));;

let reachableInvariant = Miz3_inline.prove
 (`!p p'. reachable p p'  ==>  oriented_area p = oriented_area p'`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:188:4:reachableInvariant:0", {miz|forall p p'. reachable p p' ==> oriented_area p = oriented_area p'
proof
  forall p p'. reachableN p p' 0 ==> oriented_area p = oriented_area p' [base] by ASM_MESON_TAC [reachableN_CLAUSES; moveInvariant];
  now [step]
    let n be num;
    assume forall p p'. reachableN p p' n ==> oriented_area p = oriented_area p' [hyp];
    thus forall p p'.
        reachableN p p' (SUC n) ==> oriented_area p = oriented_area p' by ASM_MESON_TAC [reachableN_CLAUSES; moveInvariant], hyp;
  end;
  forall n p p'. reachableN p p' n ==> oriented_area p = oriented_area p' [sufficient] by INDUCT_TAC, base, step;
qed by SIMP_TAC [ReachLemma; LEFT_IMP_EXISTS_THM; SWAP_FORALL_THM], sufficient;
|miz}));;

let move2Cond = new_definition
  `! A B A' B':real^2. move2Cond A B A' B'  <=>
  ~collinear {B,A,A'} /\ ~collinear {A',B,B'}   \/
  ~collinear {A,B,B'} /\ ~collinear {B',A,A'}`;;

let reachableN_One = Miz3_inline.prove
 (`reachableN P0 P1 1 <=> move P0 P1`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:198:4:reachableN_One:0", {miz|parameter P0 P1 be real^2#real^2#real^2;
reachableN P0 P1 1 <=> move P0 P1 by MESON_TAC [ONE; reachableN; reachableN_CLAUSES];
|miz}));;

let reachableN_Two = Miz3_inline.prove
 (`reachableN P0 P2 2 <=> ?P1. move P0 P1 /\ move P1 P2`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:202:4:reachableN_Two:0", {miz|parameter P0 P2 be real^2#real^2#real^2;
reachableN P0 P2 2 <=> (exists P1. move P0 P1 /\ move P1 P2) by MESON_TAC [TWO; reachableN_One; reachableN_CLAUSES];
|miz}));;

let reachableN_Three = Miz3_inline.prove
 (`reachableN P0 P3 3  <=>  ?P1 P2. move P0 P1 /\ move P1 P2 /\ move P2 P3`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:206:4:reachableN_Three:0", {miz|parameter P0 P3 be real^2#real^2#real^2;
reachableN P0 P3 3 <=>
(exists P1 P2. move P0 P1 /\ move P1 P2 /\ move P2 P3) by MESON_TAC
  [ARITH_RULE `3 = SUC 2`; reachableN_Two; reachableN_CLAUSES];
|miz}));;

let reachableN_Four = Miz3_inline.prove
 (`reachableN P0 P4 4  <=>  ?P1 P2 P3. move P0 P1 /\ move P1 P2 /\
  move P2 P3 /\ move P3 P4`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:210:4:reachableN_Four:0", {miz|parameter P0 P4 be real^2#real^2#real^2;
reachableN P0 P4 4 <=>
(exists P1 P2 P3. move P0 P1 /\ move P1 P2 /\ move P2 P3 /\ move P3 P4) by MESON_TAC
  [ARITH_RULE `4 = SUC 3`; reachableN_Three; reachableN_CLAUSES];
|miz}));;

let reachableN_Five = Miz3_inline.prove
 (`reachableN P0 P5 5  <=>  ?P1 P2 P3 P4. move P0 P1 /\ move P1 P2 /\
  move P2 P3 /\ move P3 P4 /\ move P4 P5`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:215:4:reachableN_Five:0", {miz|parameter P0 P5 be real^2#real^2#real^2;
reachableN P0 P5 5 <=>
(exists P1 P2 P3 P4.
     move P0 P1 /\ move P1 P2 /\ move P2 P3 /\ move P3 P4 /\ move P4 P5) by (REWRITE_TAC [ARITH_RULE `5 = SUC 4`; reachableN_CLAUSES] THEN MESON_TAC [reachableN_Four]);
|miz}));;

let moveSymmetry = Miz3_inline.prove
 (`move (A,B,C) (A',B',C') ==>
  move (B,C,A) (B',C',A') /\ move (C,A,B) (C',A',B') /\
  move (A,C,B) (A',C',B') /\ move (B,A,C) (B',A',C') /\ move (C,B,A) (C',B',A')`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:221:4:moveSymmetry:0", {miz|parameter C B A C' B' A' be real^2;
(move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
((A:real^2),(B:real^2),(C:real^2))
((A':real^2),(B':real^2),(C':real^2))
==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((B:real^2),(C:real^2),(A:real^2))
    ((B':real^2),(C':real^2),(A':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((C:real^2),(A:real^2),(B:real^2))
    ((C':real^2),(A':real^2),(B':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(C:real^2),(B:real^2))
    ((A':real^2),(C':real^2),(B':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((B:real^2),(A:real^2),(C:real^2))
    ((B':real^2),(A':real^2),(C':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((C:real^2),(B:real^2),(A:real^2))
    ((C':real^2),(B':real^2),(A':real^2)) [1]
proof
  (!(A:real^2) (B:real^2) (C:real^2) (A':real^2).
       (collinear:(real^2->bool)->bool)
       {(vec:num->real^2) 0,
        (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2),
        (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)}
       ==> (collinear:(real^2->bool)->bool)
           {(vec:num->real^2) 0,
            (vector_sub:real^2->real^2->real^2) (B:real^2) (C:real^2),
            (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)})
  ==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((A:real^2),(B:real^2),(C:real^2))
      ((A':real^2),(B':real^2),(C':real^2))
  ==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((B:real^2),(C:real^2),(A:real^2))
      ((B':real^2),(C':real^2),(A':real^2)) /\
      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((C:real^2),(A:real^2),(B:real^2))
      ((C':real^2),(A':real^2),(B':real^2)) /\
      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((A:real^2),(C:real^2),(B:real^2))
      ((A':real^2),(C':real^2),(B':real^2)) /\
      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((B:real^2),(A:real^2),(C:real^2))
      ((B':real^2),(A':real^2),(C':real^2)) /\
      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((C:real^2),(B:real^2),(A:real^2))
      ((C':real^2),(B':real^2),(A':real^2)) [2]
  proof
    assume !(A:real^2) (B:real^2) (C:real^2) (A':real^2).
               (collinear:(real^2->bool)->bool)
               {(vec:num->real^2) 0,
                (vector_sub:real^2->real^2->real^2) (C:real^2)
                (B:real^2),
                (vector_sub:real^2->real^2->real^2) (A':real^2)
                (A:real^2)}
               ==> (collinear:(real^2->bool)->bool)
                   {(vec:num->real^2) 0,
                    (vector_sub:real^2->real^2->real^2) (B:real^2)
                    (C:real^2),
                    (vector_sub:real^2->real^2->real^2) (A':real^2)
                    (A:real^2)} [3];
    (!(A:real^2) (B:real^2) (C:real^2) (A':real^2).
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)}
    ==> (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)})
    ==> (B:real^2) = (B':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)} \/
    (A:real^2) = (A':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)} \/
    (A:real^2) = (A':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)}
    ==> ((C:real^2) = (C':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)} \/
    (B:real^2) = (B':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)} \/
    (B:real^2) = (B':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)}) /\
    ((A:real^2) = (A':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)} \/
    (C:real^2) = (C':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)} \/
    (C:real^2) = (C':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)}) /\
    ((C:real^2) = (C':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)} \/
    (A:real^2) = (A':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)} \/
    (A:real^2) = (A':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)}) /\
    ((A:real^2) = (A':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (A:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)} \/
    (B:real^2) = (B':real^2) /\
    (C:real^2) = (C':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)} \/
    (B:real^2) = (B':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)}) /\
    ((B:real^2) = (B':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2),
    (vector_sub:real^2->real^2->real^2) (C':real^2) (C:real^2)} \/
    (C:real^2) = (C':real^2) /\
    (A:real^2) = (A':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (A:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (B':real^2) (B:real^2)} \/
    (C:real^2) = (C':real^2) /\
    (B:real^2) = (B':real^2) /\
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0,
    (vector_sub:real^2->real^2->real^2) (B:real^2) (C:real^2),
    (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2)}) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (so (REWRITE_TAC [move])),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_TAC ""
  (parse_term
     "!A B C A':real^2. collinear {vec 0, C - B, A' - A}\n  ==> collinear {vec 0, B - C, A' - A}")
  [then_ (REWRITE_TAC [COLLINEAR_3_2Dzero]) VEC2_TAC]),2;
|miz}));;

let reachableNSymmetry = Miz3_inline.prove
 (`! n. ! A B C A' B' C'. reachableN (A,B,C) (A',B',C') n  ==>
reachableN (B,C,A) (B',C',A') n  /\  reachableN (C,A,B) (C',A',B') n /\
reachableN (A,C,B) (A',C',B') n  /\  reachableN (B,A,C) (B',A',C') n /\
reachableN (C,B,A) (C',B',A') n`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:230:4:reachableNSymmetry:0", {miz|!(n:num) (A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    (n:num)
    ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((B:real^2),(C:real^2),(A:real^2))
        ((B':real^2),(C':real^2),(A':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((C:real^2),(A:real^2),(B:real^2))
        ((C':real^2),(A':real^2),(B':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((A:real^2),(C:real^2),(B:real^2))
        ((A':real^2),(C':real^2),(B':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((B:real^2),(A:real^2),(C:real^2))
        ((B':real^2),(A':real^2),(C':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((C:real^2),(B:real^2),(A:real^2))
        ((C':real^2),(B':real^2),(A':real^2))
        (n:num) [1]
proof
  !(C:real^2) (B:real^2) (A:real^2) (C':real^2) (B':real^2) (A':real^2) 
      (n:num).
      (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((A:real^2),(B:real^2),(C:real^2))
           ((A':real^2),(B':real^2),(C':real^2))
           (n:num)
           ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(C:real^2),(A:real^2))
               ((B':real^2),(C':real^2),(A':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(A:real^2),(B:real^2))
               ((C':real^2),(A':real^2),(B':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(C:real^2),(B:real^2))
               ((A':real^2),(C':real^2),(B':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(A:real^2),(C:real^2))
               ((B':real^2),(A':real^2),(C':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(B:real^2),(A:real^2))
               ((C':real^2),(B':real^2),(A':real^2))
               (n:num))
      ==> (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((A':real^2),(B':real^2),(C':real^2)))
      ==> (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(C:real^2),(A:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((B':real^2),(C':real^2),(A':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(A:real^2),(B:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((C':real^2),(A':real^2),(B':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(C:real^2),(B:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((A':real^2),(C':real^2),(B':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(A:real^2),(C:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((B':real^2),(A':real^2),(C':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(B:real^2),(A:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((C':real^2),(B':real^2),(A':real^2))) [2]
  proof
    let C B A C' B' A' be real^2;
    let n be num;
    assume !(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) 
               (C':real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(C':real^2))
               (n:num)
               ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((B:real^2),(C:real^2),(A:real^2))
                   ((B':real^2),(C':real^2),(A':real^2))
                   (n:num) /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((C:real^2),(A:real^2),(B:real^2))
                   ((C':real^2),(A':real^2),(B':real^2))
                   (n:num) /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(C:real^2),(B:real^2))
                   ((A':real^2),(C':real^2),(B':real^2))
                   (n:num) /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((B:real^2),(A:real^2),(C:real^2))
                   ((B':real^2),(A':real^2),(C':real^2))
                   (n:num) /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((C:real^2),(B:real^2),(A:real^2))
                   ((C':real^2),(B':real^2),(A':real^2))
                   (n:num) [3];
    !(X:real^2) (Y:real^2) (Z:real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((X:real^2),(Y:real^2),(Z:real^2))
    (n:num) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((X:real^2),(Y:real^2),(Z:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((B:real^2),(C:real^2),(A:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((B':real^2),(C':real^2),(A':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((C:real^2),(A:real^2),(B:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((C':real^2),(A':real^2),(B':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((A:real^2),(C:real^2),(B:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((A':real^2),(C':real^2),(B':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((B:real^2),(A:real^2),(C:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((B':real^2),(A':real^2),(C':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((C:real^2),(B:real^2),(A:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((C':real^2),(B':real^2),(A':real^2))) [4]
    proof
      let X Y Z be real^2;
      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
      ((A:real^2),(B:real^2),(C:real^2))
      ((X:real^2),(Y:real^2),(Z:real^2))
      (n:num) /\
      (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
      ((X:real^2),(Y:real^2),(Z:real^2))
      ((A':real^2),(B':real^2),(C':real^2))
      ==> (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(C:real^2),(A:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((B':real^2),(C':real^2),(A':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(A:real^2),(B:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((C':real^2),(A':real^2),(B':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(C:real^2),(B:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((A':real^2),(C':real^2),(B':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(A:real^2),(C:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((B':real^2),(A':real^2),(C':real^2))) /\
          (?(q:real^2#real^2#real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(B:real^2),(A:real^2))
               (q:real^2#real^2#real^2)
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               (q:real^2#real^2#real^2)
               ((C':real^2),(B':real^2),(A':real^2))) [5]
      proof
        assume (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((X:real^2),(Y:real^2),(Z:real^2))
               (n:num) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((X:real^2),(Y:real^2),(Z:real^2))
               ((A':real^2),(B':real^2),(C':real^2)) [6];
        ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         ((B:real^2),(C:real^2),(A:real^2))
         ((Y:real^2),(Z:real^2),(X:real^2))
         (n:num) /\
         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
         ((Y:real^2),(Z:real^2),(X:real^2))
         ((B':real^2),(C':real^2),(A':real^2))) /\
        ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         ((C:real^2),(A:real^2),(B:real^2))
         ((Z:real^2),(X:real^2),(Y:real^2))
         (n:num) /\
         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
         ((Z:real^2),(X:real^2),(Y:real^2))
         ((C':real^2),(A':real^2),(B':real^2))) /\
        ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         ((A:real^2),(C:real^2),(B:real^2))
         ((X:real^2),(Z:real^2),(Y:real^2))
         (n:num) /\
         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
         ((X:real^2),(Z:real^2),(Y:real^2))
         ((A':real^2),(C':real^2),(B':real^2))) /\
        ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         ((B:real^2),(A:real^2),(C:real^2))
         ((Y:real^2),(X:real^2),(Z:real^2))
         (n:num) /\
         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
         ((Y:real^2),(X:real^2),(Z:real^2))
         ((B':real^2),(A':real^2),(C':real^2))) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((C:real^2),(B:real^2),(A:real^2))
        ((Z:real^2),(Y:real^2),(X:real^2))
        (n:num) /\
        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
        ((Z:real^2),(Y:real^2),(X:real^2))
        ((C':real^2),(B':real^2),(A':real^2)) [7]
          by MIZ3_HOL_CONTEXT ["nStep"; "XYZexists"] (HYP SIMP_TAC "nStep XYZexists" [moveSymmetry]),3,6;
        ?(q:real^2#real^2#real^2) (q':real^2#real^2#real^2) (q'':real^2#real^2#real^2) 
            (q''':real^2#real^2#real^2) (q'''':real^2#real^2#real^2).
            ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((B:real^2),(C:real^2),(A:real^2))
             (q:real^2#real^2#real^2)
             (n:num) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             (q:real^2#real^2#real^2)
             ((B':real^2),(C':real^2),(A':real^2))) /\
            ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((C:real^2),(A:real^2),(B:real^2))
             (q':real^2#real^2#real^2)
             (n:num) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             (q':real^2#real^2#real^2)
             ((C':real^2),(A':real^2),(B':real^2))) /\
            ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(C:real^2),(B:real^2))
             (q'':real^2#real^2#real^2)
             (n:num) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             (q'':real^2#real^2#real^2)
             ((A':real^2),(C':real^2),(B':real^2))) /\
            ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((B:real^2),(A:real^2),(C:real^2))
             (q''':real^2#real^2#real^2)
             (n:num) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             (q''':real^2#real^2#real^2)
             ((B':real^2),(A':real^2),(C':real^2))) /\
            (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
            ((C:real^2),(B:real^2),(A:real^2))
            (q'''':real^2#real^2#real^2)
            (n:num) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            (q'''':real^2#real^2#real^2)
            ((C':real^2),(B':real^2),(A':real^2)) [8] by MIZ3_HOL_BRANCHES ["nStep"; "XYZexists"] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(Y,Z,X):triple";
  parse_term "(Z,X,Y):triple";
  parse_term "(X,Z,Y):triple";
  parse_term "(Y,X,Z):triple";
  parse_term "(Z,Y,X):triple"]),3,6,7;
      qed
        by MIZ3_HOL_BRANCHES ["nStep"; "XYZexists"] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM]),3,6,8;
    qed by MIZ3_HOL_BRANCHES ["nStep"] 1 (INTRO_TAC "XYZexists"),3,5;
    !(p1:real^2) (p1':real^2) (p2:real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((p1:real^2),(p1':real^2),(p2:real^2))
    (n:num) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((p1:real^2),(p1':real^2),(p2:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((B:real^2),(C:real^2),(A:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((B':real^2),(C':real^2),(A':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((C:real^2),(A:real^2),(B:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((C':real^2),(A':real^2),(B':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((A:real^2),(C:real^2),(B:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((A':real^2),(C':real^2),(B':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((B:real^2),(A:real^2),(C:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((B':real^2),(A':real^2),(C':real^2))) /\
    (?(q:real^2#real^2#real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((C:real^2),(B:real^2),(A:real^2))
       (q:real^2#real^2#real^2)
       (n:num) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       (q:real^2#real^2#real^2)
       ((C':real^2),(B':real^2),(A':real^2))) [9]
      by MIZ3_HOL_BRANCHES ["nStep"] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "X:real^2"; parse_term "Y:real^2"; parse_term "Z:real^2"]),3,4;
  qed
    by MIZ3_HOL_BRANCHES ["nStep"] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM]),3,9;
  !(n:num).
      (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((A:real^2),(B:real^2),(C:real^2))
           ((A':real^2),(B':real^2),(C':real^2))
           (n:num)
           ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(C:real^2),(A:real^2))
               ((B':real^2),(C':real^2),(A':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(A:real^2),(B:real^2))
               ((C':real^2),(A':real^2),(B':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(C:real^2),(B:real^2))
               ((A':real^2),(C':real^2),(B':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((B:real^2),(A:real^2),(C:real^2))
               ((B':real^2),(A':real^2),(C':real^2))
               (n:num) /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((C:real^2),(B:real^2),(A:real^2))
               ((C':real^2),(B':real^2),(A':real^2))
               (n:num))
      ==> (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
               (?(q:real^2#real^2#real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    (q:real^2#real^2#real^2)
                    (n:num) /\
                    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                    (q:real^2#real^2#real^2)
                    ((A':real^2),(B':real^2),(C':real^2)))
               ==> (?(q:real^2#real^2#real^2).
                        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                        ((B:real^2),(C:real^2),(A:real^2))
                        (q:real^2#real^2#real^2)
                        (n:num) /\
                        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                        (q:real^2#real^2#real^2)
                        ((B':real^2),(C':real^2),(A':real^2))) /\
                   (?(q:real^2#real^2#real^2).
                        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                        ((C:real^2),(A:real^2),(B:real^2))
                        (q:real^2#real^2#real^2)
                        (n:num) /\
                        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                        (q:real^2#real^2#real^2)
                        ((C':real^2),(A':real^2),(B':real^2))) /\
                   (?(q:real^2#real^2#real^2).
                        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                        ((A:real^2),(C:real^2),(B:real^2))
                        (q:real^2#real^2#real^2)
                        (n:num) /\
                        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                        (q:real^2#real^2#real^2)
                        ((A':real^2),(C':real^2),(B':real^2))) /\
                   (?(q:real^2#real^2#real^2).
                        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                        ((B:real^2),(A:real^2),(C:real^2))
                        (q:real^2#real^2#real^2)
                        (n:num) /\
                        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                        (q:real^2#real^2#real^2)
                        ((B':real^2),(A':real^2),(C':real^2))) /\
                   (?(q:real^2#real^2#real^2).
                        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                        ((C:real^2),(B:real^2),(A:real^2))
                        (q:real^2#real^2#real^2)
                        (n:num) /\
                        (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                        (q:real^2#real^2#real^2)
                        ((C':real^2),(B':real^2),(A':real^2)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!n;nStep; !A B C A' B' C'"),2;
  (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
       (A:real^2),(B:real^2),(C:real^2) =
       (A':real^2),(B':real^2),(C':real^2)
       ==> (B:real^2),(C:real^2),(A:real^2) =
           (B':real^2),(C':real^2),(A':real^2) /\
           (C:real^2),(A:real^2),(B:real^2) =
           (C':real^2),(A':real^2),(B':real^2) /\
           (A:real^2),(C:real^2),(B:real^2) =
           (A':real^2),(C':real^2),(B':real^2) /\
           (B:real^2),(A:real^2),(C:real^2) =
           (B':real^2),(A':real^2),(C':real^2) /\
           (C:real^2),(B:real^2),(A:real^2) =
           (C':real^2),(B':real^2),(A':real^2)) /\
  (!(n:num).
       (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
            (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
            ((A:real^2),(B:real^2),(C:real^2))
            ((A':real^2),(B':real^2),(C':real^2))
            (n:num)
            ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((B:real^2),(C:real^2),(A:real^2))
                ((B':real^2),(C':real^2),(A':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((C:real^2),(A:real^2),(B:real^2))
                ((C':real^2),(A':real^2),(B':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((A:real^2),(C:real^2),(B:real^2))
                ((A':real^2),(C':real^2),(B':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((B:real^2),(A:real^2),(C:real^2))
                ((B':real^2),(A':real^2),(C':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((C:real^2),(B:real^2),(A:real^2))
                ((C':real^2),(B':real^2),(A':real^2))
                (n:num))
       ==> (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
                (?(q:real^2#real^2#real^2).
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     (q:real^2#real^2#real^2)
                     (n:num) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     (q:real^2#real^2#real^2)
                     ((A':real^2),(B':real^2),(C':real^2)))
                ==> (?(q:real^2#real^2#real^2).
                         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         ((B:real^2),(C:real^2),(A:real^2))
                         (q:real^2#real^2#real^2)
                         (n:num) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         (q:real^2#real^2#real^2)
                         ((B':real^2),(C':real^2),(A':real^2))) /\
                    (?(q:real^2#real^2#real^2).
                         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         ((C:real^2),(A:real^2),(B:real^2))
                         (q:real^2#real^2#real^2)
                         (n:num) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         (q:real^2#real^2#real^2)
                         ((C':real^2),(A':real^2),(B':real^2))) /\
                    (?(q:real^2#real^2#real^2).
                         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         ((A:real^2),(C:real^2),(B:real^2))
                         (q:real^2#real^2#real^2)
                         (n:num) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         (q:real^2#real^2#real^2)
                         ((A':real^2),(C':real^2),(B':real^2))) /\
                    (?(q:real^2#real^2#real^2).
                         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         ((B:real^2),(A:real^2),(C:real^2))
                         (q:real^2#real^2#real^2)
                         (n:num) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         (q:real^2#real^2#real^2)
                         ((B':real^2),(A':real^2),(C':real^2))) /\
                    (?(q:real^2#real^2#real^2).
                         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                         ((C:real^2),(B:real^2),(A:real^2))
                         (q:real^2#real^2#real^2)
                         (n:num) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         (q:real^2#real^2#real^2)
                         ((C':real^2),(B':real^2),(A':real^2))))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PAIR_EQ]),10;
  (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       ((A:real^2),(B:real^2),(C:real^2))
       ((A':real^2),(B':real^2),(C':real^2))
       0
       ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((B:real^2),(C:real^2),(A:real^2))
           ((B':real^2),(C':real^2),(A':real^2))
           0 /\
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((C:real^2),(A:real^2),(B:real^2))
           ((C':real^2),(A':real^2),(B':real^2))
           0 /\
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((A:real^2),(C:real^2),(B:real^2))
           ((A':real^2),(C':real^2),(B':real^2))
           0 /\
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((B:real^2),(A:real^2),(C:real^2))
           ((B':real^2),(A':real^2),(C':real^2))
           0 /\
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((C:real^2),(B:real^2),(A:real^2))
           ((C':real^2),(B':real^2),(A':real^2))
           0) /\
  (!(n:num).
       (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
            (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
            ((A:real^2),(B:real^2),(C:real^2))
            ((A':real^2),(B':real^2),(C':real^2))
            (n:num)
            ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((B:real^2),(C:real^2),(A:real^2))
                ((B':real^2),(C':real^2),(A':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((C:real^2),(A:real^2),(B:real^2))
                ((C':real^2),(A':real^2),(B':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((A:real^2),(C:real^2),(B:real^2))
                ((A':real^2),(C':real^2),(B':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((B:real^2),(A:real^2),(C:real^2))
                ((B':real^2),(A':real^2),(C':real^2))
                (n:num) /\
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((C:real^2),(B:real^2),(A:real^2))
                ((C':real^2),(B':real^2),(A':real^2))
                (n:num))
       ==> (!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
                (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                ((A:real^2),(B:real^2),(C:real^2))
                ((A':real^2),(B':real^2),(C':real^2))
                ((SUC:num->num) (n:num))
                ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((B:real^2),(C:real^2),(A:real^2))
                    ((B':real^2),(C':real^2),(A':real^2))
                    ((SUC:num->num) (n:num)) /\
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((C:real^2),(A:real^2),(B:real^2))
                    ((C':real^2),(A':real^2),(B':real^2))
                    ((SUC:num->num) (n:num)) /\
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(C:real^2),(B:real^2))
                    ((A':real^2),(C':real^2),(B':real^2))
                    ((SUC:num->num) (n:num)) /\
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((B:real^2),(A:real^2),(C:real^2))
                    ((B':real^2),(A':real^2),(C':real^2))
                    ((SUC:num->num) (n:num)) /\
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((C:real^2),(B:real^2),(A:real^2))
                    ((C':real^2),(B':real^2),(A':real^2))
                    ((SUC:num->num) (n:num)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [reachableN_CLAUSES]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),12;
|miz}));;

let ORIENTED_AREA_COLLINEAR_CONG = Miz3_inline.prove
 (`! A B C A' B' C.
        oriented_area (A,B,C) = oriented_area (A',B',C')
        ==> (collinear {A,B,C} <=> collinear {A',B',C'})`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:246:4:ORIENTED_AREA_COLLINEAR_CONG:0", {miz|parameter C' be real^2;
!A B (C:?355487) A' B' C. (oriented_area (A,B,C) = oriented_area (A',B',C')
==> (collinear {A, B, C} <=> collinear {A', B', C'})) by (REWRITE_TAC [COLLINEAR_3_2D; oriented_area] THEN CONV_TAC REAL_RING);
|miz}));;

let Basic2move_THM = Miz3_inline.prove
 (`! A B C A'. ~collinear {A,B,C} /\ ~collinear {B,A,A'} ==>
  ?X. move (A,B,C) (A,B,X)  /\  move (A,B,X) (A',B,X)`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:252:4:Basic2move_THM:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(B:real^2), (A:real^2), (A':real^2)}
    ==> (?(X:real^2).
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A:real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(X:real^2))) [1]
proof
  !(C:real^2) (A:real^2) (A':real^2) (B:real^2).
      ~(collinear:(real^2->bool)->bool)
       {(B:real^2), (A:real^2), (A':real^2)}
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (?(X:real^2).
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A:real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(X:real^2))) [2]
  proof
    let C A A' B be real^2;
    assume ~(collinear:(real^2->bool)->bool)
            {(B:real^2), (A:real^2), (A':real^2)} [3];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [4];
    (!(r:real).
    (r:real) % (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2) =
    (real_neg:real->real) (r:real) %
    (vector_sub:real^2->real^2->real^2) (B:real^2) (A:real^2) /\
    (r:real) % (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2) =
    (vector_add:real^2->real^2->real^2)
    ((r:real) % (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2))
    ((real_of_num:num->real)0 %
    (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2)))
    ==> (?(X:real^2).
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A:real^2),(B:real^2),(X:real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(B:real^2),(X:real^2))
    ((A':real^2),(B:real^2),(X:real^2))) [5]
    proof
      assume !(r:real).
                 (r:real) %
                 (vector_sub:real^2->real^2->real^2) (A:real^2)
                 (B:real^2) =
                 (real_neg:real->real) (r:real) %
                 (vector_sub:real^2->real^2->real^2) (B:real^2)
                 (A:real^2) /\
                 (r:real) %
                 (vector_sub:real^2->real^2->real^2) (A:real^2)
                 (B:real^2) =
                 (vector_add:real^2->real^2->real^2)
                 ((r:real) %
                  (vector_sub:real^2->real^2->real^2) (A:real^2)
                  (B:real^2))
                 ((real_of_num:num->real)0 %
                  (vector_sub:real^2->real^2->real^2) (C:real^2)
                  (B:real^2)) [6];
      ~(?(r:real).
            (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2) =
            (r:real) %
            (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2))
      ==> (?(X:real^2).
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A:real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(X:real^2))) [7]
      proof
        assume ~(?(r:real).
                     (vector_sub:real^2->real^2->real^2) (A':real^2)
                     (A:real^2) =
                     (r:real) %
                     (vector_sub:real^2->real^2->real^2) (A:real^2)
                     (B:real^2)) [8];
        !(r:real) (t:real).
            (vector_sub:real^2->real^2->real^2) (A':real^2) (A:real^2) =
            (vector_add:real^2->real^2->real^2)
            ((r:real) %
             (vector_sub:real^2->real^2->real^2) (A:real^2) (B:real^2))
            ((t:real) %
             (vector_sub:real^2->real^2->real^2) (C:real^2) (B:real^2))
            ==> (?(X:real^2).
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A:real^2),(B:real^2),(X:real^2)) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A:real^2),(B:real^2),(X:real^2))
                     ((A':real^2),(B:real^2),(X:real^2))) [9]
        proof
          let r t be real;
          assume (vector_sub:real^2->real^2->real^2) (A':real^2)
                 (A:real^2) =
                 (vector_add:real^2->real^2->real^2)
                 ((r:real) %
                  (vector_sub:real^2->real^2->real^2) (A:real^2)
                  (B:real^2))
                 ((t:real) %
                  (vector_sub:real^2->real^2->real^2) (C:real^2)
                  (B:real^2)) [10];
          ~((t:real) = (real_of_num:num->real)0)
          ==> (?(X:real^2).
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A:real^2),(B:real^2),(X:real^2)) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   ((A:real^2),(B:real^2),(X:real^2))
                   ((A':real^2),(B:real^2),(X:real^2))) [11]
          proof
            assume ~((t:real) = (real_of_num:num->real)0) [12];
            !(X:real^2) (s:real).
                (s:real) =
                (real_div:real->real->real) (r:real) (t:real) /\
                (X:real^2) =
                (vector_add:real^2->real^2->real^2) (C:real^2)
                ((s:real) %
                 (vector_sub:real^2->real^2->real^2) (A:real^2)
                 (B:real^2))
                ==> (?(X:real^2).
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         ((A:real^2),(B:real^2),(C:real^2))
                         ((A:real^2),(B:real^2),(X:real^2)) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         ((A:real^2),(B:real^2),(X:real^2))
                         ((A':real^2),(B:real^2),(X:real^2))) [13]
            proof
              let X be real^2;
              let s be real;
              assume (s:real) =
                     (real_div:real->real->real) (r:real) (t:real) /\
                     (X:real^2) =
                     (vector_add:real^2->real^2->real^2) (C:real^2)
                     ((s:real) %
                      (vector_sub:real^2->real^2->real^2) (A:real^2)
                      (B:real^2)) [14];
              (vector_sub:real^2->real^2->real^2) (A':real^2)
              (A:real^2) =
              (vector_add:real^2->real^2->real^2)
              ((real_mul:real->real->real) (t:real) (s:real) %
               (vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2))
              ((t:real) %
               (vector_sub:real^2->real^2->real^2) (C:real^2)
               (B:real^2))
              ==> (?(X:real^2).
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A:real^2),(B:real^2),(C:real^2))
                       ((A:real^2),(B:real^2),(X:real^2)) /\
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A:real^2),(B:real^2),(X:real^2))
                       ((A':real^2),(B:real^2),(X:real^2))) [15]
              proof
                assume (vector_sub:real^2->real^2->real^2) (A':real^2)
                       (A:real^2) =
                       (vector_add:real^2->real^2->real^2)
                       ((real_mul:real->real->real) (t:real) (s:real) %
                        (vector_sub:real^2->real^2->real^2) (A:real^2)
                        (B:real^2))
                       ((t:real) %
                        (vector_sub:real^2->real^2->real^2) (C:real^2)
                        (B:real^2)) [16];
                (vector_sub:real^2->real^2->real^2) (A':real^2)
                (A:real^2) =
                (t:real) %
                (vector_sub:real^2->real^2->real^2) (X:real^2)
                (B:real^2) /\
                (vector_sub:real^2->real^2->real^2) (X:real^2)
                (C:real^2) =
                (real_neg:real->real) (s:real) %
                (vector_sub:real^2->real^2->real^2) (B:real^2)
                (A:real^2)
                ==> (?(X:real^2).
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         ((A:real^2),(B:real^2),(C:real^2))
                         ((A:real^2),(B:real^2),(X:real^2)) /\
                         (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                         ((A:real^2),(B:real^2),(X:real^2))
                         ((A':real^2),(B:real^2),(X:real^2))) [17]
                proof
                  assume (vector_sub:real^2->real^2->real^2)
                         (A':real^2)
                         (A:real^2) =
                         (t:real) %
                         (vector_sub:real^2->real^2->real^2) (X:real^2)
                         (B:real^2) /\
                         (vector_sub:real^2->real^2->real^2) (X:real^2)
                         (C:real^2) =
                         (real_neg:real->real) (s:real) %
                         (vector_sub:real^2->real^2->real^2) (B:real^2)
                         (A:real^2) [18];
                  (collinear:(real^2->bool)->bool)
                  {(vec:num->real^2) 0,
                   (vector_sub:real^2->real^2->real^2) (B:real^2)
                   (A:real^2),
                   (vector_sub:real^2->real^2->real^2) (X:real^2)
                   (C:real^2)} /\
                  (collinear:(real^2->bool)->bool)
                  {(vec:num->real^2) 0,
                   (vector_sub:real^2->real^2->real^2) (X:real^2)
                   (B:real^2),
                   (vector_sub:real^2->real^2->real^2) (A':real^2)
                   (A:real^2)}
                  ==> (?(X:real^2).
                           (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                           ((A:real^2),(B:real^2),(C:real^2))
                           ((A:real^2),(B:real^2),(X:real^2)) /\
                           (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                           ((A:real^2),(B:real^2),(X:real^2))
                           ((A':real^2),(B:real^2),(X:real^2))) [19]
                  proof
                    assume (collinear:(real^2->bool)->bool)
                           {(vec:num->real^2) 0,
                            (vector_sub:real^2->real^2->real^2)
                            (B:real^2)
                            (A:real^2),
                            (vector_sub:real^2->real^2->real^2)
                            (X:real^2)
                            (C:real^2)} /\
                           (collinear:(real^2->bool)->bool)
                           {(vec:num->real^2) 0,
                            (vector_sub:real^2->real^2->real^2)
                            (X:real^2)
                            (B:real^2),
                            (vector_sub:real^2->real^2->real^2)
                            (A':real^2)
                            (A:real^2)} [20];
                  qed
                    by MIZ3_HOL_CONTEXT ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"; "tNonzero"; "Xexists"; ""; ""; ""] (so (MESON_TAC [move])),4,3,6,8,10,12,14,16,18,20;
                qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"; "tNonzero"; "Xexists"; ""; ""] 1 (SUBGOAL_TAC ""
  (parse_term
     "collinear {vec 0,B - (A:real^2),X - C}  /\\  collinear {vec 0,X - B,A' - A}")
  [so (HYP MESON_TAC "" [COLLINEAR_LEMMA])]),4,3,6,8,10,12,14,16,18,19;
              qed
                by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"; "tNonzero"; "Xexists"; ""] 1 (SUBGOAL_TAC ""
  (parse_term
     "A' - (A:real^2) = t % (X - B) /\\ X - C = (-- s) % (B - (A:real^2))")
  [then_ (so (HYP REWRITE_TAC "Xexists" [])) VEC2_TAC]),4,3,6,8,10,12,14,16,17;
            qed
              by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"; "tNonzero"; "Xexists"] 1 (SUBGOAL_TAC ""
  (parse_term "A' - (A:real^2) = (t * s) % (A - B) + t % (C - B)")
  [so (HYP MESON_TAC "rExists tNonzero" [REAL_DIV_LMUL])]),4,3,6,8,10,12,14,15;
          qed
            by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"; "tNonzero"] 1 (exec_tactic "consider \"s X such that\"\n  (parse_term \"s = r / t  /\\\\  X:real^2 = C + s % (A - B)\")\n  [HYP MESON_TAC \"rExists\" []] \"Xexists\""),4,3,6,8,10,12,13;
        qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"; "rExists"] 1 (SUBGOAL_TAC "tNonzero" (parse_term "~(t = &0)")
  [so (HYP MESON_TAC "add0vector_mul H2'" [])]),4,3,6,8,10,11;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"; "H2'"] 1 (exec_tactic "consider \"r t such that\"\n  (parse_term \"A' - (A:real^2) = r % (A - B) + t % (C - B)\")\n  [HYP MESON_TAC \"H1\" [COLLINEAR_3; Noncollinear_2Span]] \"rExists\""),4,3,6,8,9;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "add0vector_mul"] 1 (SUBGOAL_TAC "H2'" (parse_term "~ ? r. A' - (A:real^2) = r % (A - B)")
  [so (HYP MESON_TAC "H2" [COLLINEAR_3; COLLINEAR_LEMMA])]),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES ["H1"; "H2"] 1 (SUBGOAL_TAC "add0vector_mul"
  (parse_term
     "!r. r % ((A:real^2) - B) = (--r) % (B - A)  /\\\n  r % (A - B) = r % (A - B) + &0 % (C - B)")
  [VEC2_TAC]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A'; H1 H2"),2;
|miz}));;

let FourStepMoveAB = Miz3_inline.prove
 (`!A B C A' B'. ~collinear {A,B,C} ==>
  ~collinear {B,A,A'} /\ ~collinear {A',B,B'} ==>
  ? X Y. move (A,B,C) (A,B,X)  /\  move (A,B,X) (A',B,X)  /\
  move (A',B,X) (A',B,Y)  /\  move (A',B,Y) (A',B',Y)`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:273:4:FourStepMoveAB:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)}
    ==> ~(collinear:(real^2->bool)->bool)
         {(B:real^2), (A:real^2), (A':real^2)} /\
        ~(collinear:(real^2->bool)->bool)
         {(A':real^2), (B:real^2), (B':real^2)}
    ==> (?(X:real^2) (Y:real^2).
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A:real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A':real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(Y:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A':real^2),(B:real^2),(Y:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))) [1]
proof
  !(C:real^2) (A:real^2) (B:real^2) (A':real^2) (B':real^2).
      ~(collinear:(real^2->bool)->bool)
       {(B:real^2), (A:real^2), (A':real^2)} /\
      ~(collinear:(real^2->bool)->bool)
       {(A':real^2), (B:real^2), (B':real^2)}
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (?(X:real^2) (Y:real^2).
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A:real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A':real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(Y:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A':real^2),(B:real^2),(Y:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))) [2]
  proof
    let C A B A' B' be real^2;
    assume ~(collinear:(real^2->bool)->bool)
            {(B:real^2), (A:real^2), (A':real^2)} /\
           ~(collinear:(real^2->bool)->bool)
            {(A':real^2), (B:real^2), (B':real^2)} [3];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [4];
    !(X:real^2).
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A:real^2),(B:real^2),(X:real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(B:real^2),(X:real^2))
    ((A':real^2),(B:real^2),(X:real^2))
    ==> (?(X:real^2) (Y:real^2).
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       ((A:real^2),(B:real^2),(C:real^2))
       ((A:real^2),(B:real^2),(X:real^2)) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       ((A:real^2),(B:real^2),(X:real^2))
       ((A':real^2),(B:real^2),(X:real^2)) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       ((A':real^2),(B:real^2),(X:real^2))
       ((A':real^2),(B:real^2),(Y:real^2)) /\
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       ((A':real^2),(B:real^2),(Y:real^2))
       ((A':real^2),(B':real^2),(Y:real^2))) [5]
    proof
      let X be real^2;
      assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A:real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(X:real^2)) [6];
      ~(collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (X:real^2)} /\
      ~(collinear:(real^2->bool)->bool)
       {(A':real^2), (B:real^2), (X:real^2)}
      ==> (?(X:real^2) (Y:real^2).
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A:real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A:real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(X:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A':real^2),(B:real^2),(X:real^2))
               ((A':real^2),(B:real^2),(Y:real^2)) /\
               (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
               ((A':real^2),(B:real^2),(Y:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))) [7]
      proof
        assume ~(collinear:(real^2->bool)->bool)
                {(A:real^2), (B:real^2), (X:real^2)} /\
               ~(collinear:(real^2->bool)->bool)
                {(A':real^2), (B:real^2), (X:real^2)} [8];
        ~(collinear:(real^2->bool)->bool)
         {(B:real^2), (A':real^2), (X:real^2)}
        ==> (?(X:real^2) (Y:real^2).
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((A:real^2),(B:real^2),(C:real^2))
                 ((A:real^2),(B:real^2),(X:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((A:real^2),(B:real^2),(X:real^2))
                 ((A':real^2),(B:real^2),(X:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((A':real^2),(B:real^2),(X:real^2))
                 ((A':real^2),(B:real^2),(Y:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((A':real^2),(B:real^2),(Y:real^2))
                 ((A':real^2),(B':real^2),(Y:real^2))) [9]
        proof
          assume ~(collinear:(real^2->bool)->bool)
                  {(B:real^2), (A':real^2), (X:real^2)} [10];
          !(Y:real^2).
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              ((B:real^2),(A':real^2),(X:real^2))
              ((B:real^2),(A':real^2),(Y:real^2)) /\
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              ((B:real^2),(A':real^2),(Y:real^2))
              ((B':real^2),(A':real^2),(Y:real^2))
              ==> (?(X:real^2) (Y:real^2).
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A:real^2),(B:real^2),(C:real^2))
                       ((A:real^2),(B:real^2),(X:real^2)) /\
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A:real^2),(B:real^2),(X:real^2))
                       ((A':real^2),(B:real^2),(X:real^2)) /\
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A':real^2),(B:real^2),(X:real^2))
                       ((A':real^2),(B:real^2),(Y:real^2)) /\
                       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A':real^2),(B:real^2),(Y:real^2))
                       ((A':real^2),(B':real^2),(Y:real^2))) [11]
          proof
            let Y be real^2;
            assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   ((B:real^2),(A':real^2),(X:real^2))
                   ((B:real^2),(A':real^2),(Y:real^2)) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   ((B:real^2),(A':real^2),(Y:real^2))
                   ((B':real^2),(A':real^2),(Y:real^2)) [12];
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((A':real^2),(B:real^2),(X:real^2))
            ((A':real^2),(B:real^2),(Y:real^2)) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((A':real^2),(B:real^2),(Y:real^2))
            ((A':real^2),(B':real^2),(Y:real^2))
            ==> (?(X:real^2) (Y:real^2).
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A:real^2),(B:real^2),(X:real^2)) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A:real^2),(B:real^2),(X:real^2))
                     ((A':real^2),(B:real^2),(X:real^2)) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A':real^2),(B:real^2),(X:real^2))
                     ((A':real^2),(B:real^2),(Y:real^2)) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A':real^2),(B:real^2),(Y:real^2))
                     ((A':real^2),(B':real^2),(Y:real^2))) [13]
            proof
              assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A':real^2),(B:real^2),(X:real^2))
                     ((A':real^2),(B:real^2),(Y:real^2)) /\
                     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                     ((A':real^2),(B:real^2),(Y:real^2))
                     ((A':real^2),(B':real^2),(Y:real^2)) [14];
            qed
              by MIZ3_HOL_CONTEXT ["H1"; "H2"; "ABX"; ""; ""; "BA'Y"; ""] (so (HYP MESON_TAC "ABX" [])),4,3,6,8,10,12,14;
          qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "ABX"; ""; ""; "BA'Y"] 1 (SUBGOAL_TAC ""
  (parse_term "move (A',B,X) (A',B,Y)  /\\  move (A',B,Y) (A',B',Y)")
  [HYP MESON_TAC "BA'Y" [moveSymmetry]]),4,3,6,8,10,12,13;
        qed
          by MIZ3_HOL_BRANCHES ["H1"; "H2"; "ABX"; ""; ""] 1 (exec_tactic "consider \"Y such that\"\n  (parse_term \"move (B,A',X) (B,A',Y)  /\\\\  move (B,A',Y) (B',A',Y)\")\n  [so (HYP MESON_TAC \"H2\" [Basic2move_THM])] \"BA'Y\""),4,3,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "ABX"; ""] 1 (SUBGOAL_TAC "" (parse_term "~collinear {(B:real^2),A',X}")
  [so (MESON_TAC [collinearSymmetry])]),4,3,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES ["H1"; "H2"; "ABX"] 1 (SUBGOAL_TAC ""
  (parse_term "~collinear {(A:real^2),B,X} /\\ ~collinear {A',B,X}")
  [so (HYP MESON_TAC "H1" [moveInvariant; ORIENTED_AREA_COLLINEAR_CONG])]),4,3,6,7;
  qed
    by MIZ3_HOL_BRANCHES ["H1"; "H2"] 1 (exec_tactic "consider \"X such that\"\n  (parse_term \"move (A,B,C) (A,B,X)  /\\\\  move (A,B,X) (A',B,X)\")\n  [HYP MESON_TAC \"H1 H2\" [Basic2move_THM]] \"ABX\""),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B'; H1; H2"),2;
|miz}));;

let FourStepMoveABBAreach = Miz3_inline.prove
 (`!A B C A' B'. ~collinear {A,B,C} /\ move2Cond A B A' B' ==>
  ? Y. reachableN (A,B,C) (A',B',Y) 4`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:290:4:FourStepMoveABBAreach:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
    (B:real^2)
    (A':real^2)
    (B':real^2)
    ==> (?(Y:real^2).
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))
             4) [1]
proof
  !(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
      (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
      (B:real^2)
      (A':real^2)
      (B':real^2)
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [2]
  proof
    let A B C A' B' be real^2;
    assume (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
           (B:real^2)
           (A':real^2)
           (B':real^2) [3];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [4];
    ~(collinear:(real^2->bool)->bool) {(B:real^2), (A:real^2), (A':real^2)} /\
    ~(collinear:(real^2->bool)->bool) {(A':real^2), (B:real^2), (B':real^2)}
    ==> (?(Y:real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(Y:real^2))
    4) [5]
    proof
      assume ~(collinear:(real^2->bool)->bool)
              {(B:real^2), (A:real^2), (A':real^2)} /\
             ~(collinear:(real^2->bool)->bool)
              {(A':real^2), (B:real^2), (B':real^2)} [6];
    qed
      by MIZ3_HOL_CONTEXT ["H1"; "H2"; "Case1"] (so (HYP MESON_TAC "H1" [FourStepMoveAB; reachableN_Four])),4,3,6;
    ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (B':real^2)} /\
    ~(collinear:(real^2->bool)->bool) {(B':real^2), (A:real^2), (A':real^2)}
    ==> (?(Y:real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(Y:real^2))
    4) [7]
    proof
      assume ~(collinear:(real^2->bool)->bool)
              {(A:real^2), (B:real^2), (B':real^2)} /\
             ~(collinear:(real^2->bool)->bool)
              {(B':real^2), (A:real^2), (A':real^2)} [8];
      ~(collinear:(real^2->bool)->bool)
       {(B:real^2), (A:real^2), (C:real^2)}
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [9]
      proof
        assume ~(collinear:(real^2->bool)->bool)
                {(B:real^2), (A:real^2), (C:real^2)} [10];
        !(X:real^2) (Y:real^2).
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B:real^2),(A:real^2),(C:real^2))
            ((B:real^2),(A:real^2),(X:real^2)) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B:real^2),(A:real^2),(X:real^2))
            ((B':real^2),(A:real^2),(X:real^2)) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B':real^2),(A:real^2),(X:real^2))
            ((B':real^2),(A:real^2),(Y:real^2)) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B':real^2),(A:real^2),(Y:real^2))
            ((B':real^2),(A':real^2),(Y:real^2))
            ==> (?(Y:real^2).
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(Y:real^2))
                     4) [11]
        proof
          let X Y be real^2;
          assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B:real^2),(A:real^2),(C:real^2))
                 ((B:real^2),(A:real^2),(X:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B:real^2),(A:real^2),(X:real^2))
                 ((B':real^2),(A:real^2),(X:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B':real^2),(A:real^2),(X:real^2))
                 ((B':real^2),(A:real^2),(Y:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B':real^2),(A:real^2),(Y:real^2))
                 ((B':real^2),(A':real^2),(Y:real^2)) [12];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H2"; "Case2"; ""; ""; "BAX"] (HYP MESON_TAC "BAX" [moveSymmetry; reachableN_Four]),4,3,8,10,10,12;
        ?(Y:real^2).
            (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
            ((A:real^2),(B:real^2),(C:real^2))
            ((A':real^2),(B':real^2),(Y:real^2))
            4 [13]
          by MIZ3_HOL_BRANCHES ["H1"; "H2"; "Case2"; ""; ""] 1 (exec_tactic "consider \"X Y such that\"\n  (parse_term\n     \"move (B,A,C) (B,A,X)  /\\\\  move (B,A,X) (B',A,X)  /\\\\\\n  move (B',A,X) (B',A,Y)  /\\\\  move (B',A,Y) (B',A',Y)\")\n  [so (HYP MESON_TAC \"Case2\" [FourStepMoveAB])] \"BAX\""),4,3,8,10,10,11;
      qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "Case2"; ""] 1 (SUBGOAL_TAC "" (parse_term "~collinear {B,(A:real^2),C}")
  [HYP MESON_TAC "H1" [collinearSymmetry]]),4,3,8,10,13;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "Case2"] 1 (SUBGOAL_TAC "" (parse_term "~collinear {B,(A:real^2),C}")
  [HYP MESON_TAC "H1" [collinearSymmetry]]),4,3,8,9;
  qed
    by MIZ3_HOL_BRANCHES ["H1"; "H2"] 2 (exec_tactic "cases \"Case1 | Case2\"\n  (parse_term\n     \"~collinear {B,(A:real^2),A'} /\\\\ ~collinear {A',B,B'}  \\\\/\\n  ~collinear {A,B,B'} /\\\\ ~collinear {B',A,A'}\")\n  [HYP MESON_TAC \"H2\" [move2Cond]]"),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B'; H1 H2"),2;
|miz}));;

let NotMove2ImpliesCollinear = Miz3_inline.prove
 (`!A B C A' B' C'. ~collinear {A,B,C} /\ ~collinear {A',B',C'} /\
  ~(A = A') /\ ~(B = B') /\ ~move2Cond A B A' B' ==>
  collinear {A,B,A',B'}`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:310:4:NotMove2ImpliesCollinear:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)} /\
    ~((A:real^2) = (A':real^2)) /\
    ~((B:real^2) = (B':real^2)) /\
    ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
     (B:real^2)
     (A':real^2)
     (B':real^2)
    ==> (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [1]
proof
  !(C':real^2) (C:real^2) (A:real^2) (B:real^2) (A':real^2) (B':real^2).
      ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
       (B:real^2)
       (A':real^2)
       (B':real^2)
      ==> ~((B:real^2) = (B':real^2))
      ==> ~((A:real^2) = (A':real^2))
      ==> ~(collinear:(real^2->bool)->bool)
           {(A':real^2), (B':real^2), (C':real^2)}
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (collinear:(real^2->bool)->bool)
          {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [2]
  proof
    let C' C A B A' B' be real^2;
    assume ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
            (B:real^2)
            (A':real^2)
            (B':real^2) [3];
    assume ~((B:real^2) = (B':real^2)) [4];
    assume ~((A:real^2) = (A':real^2)) [5];
    assume ~(collinear:(real^2->bool)->bool)
            {(A':real^2), (B':real^2), (C':real^2)} [6];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [7];
    ~((A:real^2) = (B:real^2)) /\ ~((A':real^2) = (B':real^2))
    ==> (collinear:(real^2->bool)->bool)
    {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [8]
    proof
      assume ~((A:real^2) = (B:real^2)) /\ ~((A':real^2) = (B':real^2)) [9];
      {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
      {(A:real^2), (A':real^2), (B:real^2), (B':real^2)} /\
      {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
      {(B:real^2), (B':real^2), (A':real^2), (A:real^2)} /\
      {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
      {(A':real^2), (B':real^2), (B:real^2), (A:real^2)}
      ==> (collinear:(real^2->bool)->bool)
          {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [10]
      proof
        assume {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
               {(A:real^2), (A':real^2), (B:real^2), (B':real^2)} /\
               {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
               {(B:real^2), (B':real^2), (A':real^2), (A:real^2)} /\
               {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} SUBSET
               {(A':real^2), (B':real^2), (B:real^2), (A:real^2)} [11];
        (collinear:(real^2->bool)->bool)
        {(B:real^2), (A:real^2), (A':real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (B':real^2)}
        ==> (collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [12]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(B:real^2), (A:real^2), (A':real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(A:real^2), (B:real^2), (B':real^2)} [13];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"; "set4symmetry"; "Case1"] (so
  (HYP MESON_TAC "Distinct H2 H2' set4symmetry"
     [collinearSymmetry; COLLINEAR_4_3; COLLINEAR_SUBSET])),7,6,5,4,3,9,11,13;
        (collinear:(real^2->bool)->bool)
        {(B:real^2), (A:real^2), (A':real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(B':real^2), (A:real^2), (A':real^2)}
        ==> (collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [14]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(B:real^2), (A:real^2), (A':real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(B':real^2), (A:real^2), (A':real^2)} [15];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"; "set4symmetry"; "Case2"] (so
  (HYP MESON_TAC "Distinct H2 H2' set4symmetry"
     [collinearSymmetry; COLLINEAR_4_3; COLLINEAR_SUBSET])),7,6,5,4,3,9,11,15;
        (collinear:(real^2->bool)->bool)
        {(A':real^2), (B:real^2), (B':real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (B':real^2)}
        ==> (collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [16]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(A':real^2), (B:real^2), (B':real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(A:real^2), (B:real^2), (B':real^2)} [17];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"; "set4symmetry"; "Case3"] (so
  (HYP MESON_TAC "Distinct H2 H2' set4symmetry"
     [collinearSymmetry; COLLINEAR_4_3; COLLINEAR_SUBSET])),7,6,5,4,3,9,11,17;
        (collinear:(real^2->bool)->bool)
        {(A':real^2), (B:real^2), (B':real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(B':real^2), (A:real^2), (A':real^2)}
        ==> (collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [18]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(A':real^2), (B:real^2), (B':real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(B':real^2), (A:real^2), (A':real^2)} [19];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"; "set4symmetry"; "Case4"] (so
  (HYP MESON_TAC "Distinct H2 H2' set4symmetry"
     [collinearSymmetry; COLLINEAR_4_3; COLLINEAR_SUBSET])),7,6,5,4,3,9,11,19;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"; "set4symmetry"] 4 (exec_tactic "cases \"Case1 | Case2 | Case3 | Case4\"\n  (parse_term\n     \"collinear {B,(A:real^2),A'} /\\\\ collinear {A,B,B'}  \\\\/\\n  collinear {B,A,A'} /\\\\ collinear {B',A,A'}  \\\\/\\n  collinear {A',B,B'} /\\\\ collinear {A,B,B'}  \\\\/\\n  collinear {A',B,B'} /\\\\ collinear {B',A,A'}\")\n  [HYP MESON_TAC \"H3\" [move2Cond]]"),7,6,5,4,3,9,11,12,14,16,18;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2"; "H2'"; "H3"; "Distinct"] 1 (SUBGOAL_TAC "set4symmetry"
  (parse_term
     "{(A:real^2),B,A',B'} SUBSET {A,A',B,B'}  /\\\n  {A,B,A',B'} SUBSET {B,B',A',A}  /\\  {A,B,A',B'} SUBSET {A',B',B,A}")
  [SET_TAC []]),7,6,5,4,3,9,10;
  qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2"; "H2'"; "H3"] 1 (SUBGOAL_TAC "Distinct"
  (parse_term "~((A:real^2) = B) /\\ ~((A':real^2) = B')")
  [HYP MESON_TAC "H1 H1'" [Noncollinear_3ImpliesDistinct]]),7,6,5,4,3,8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B' C'; H1 H1' H2 H2' H3"),2;
|miz}));;

let DistinctImplies2moveable = Miz3_inline.prove
 (`!A B C A' B' C'. ~collinear {A,B,C} /\ ~collinear {A',B',C'} /\
  ~(A = A') /\ ~(B = B') /\ ~(C = C')  ==>
  move2Cond A B A' B' \/ move2Cond B C B' C'`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:328:4:DistinctImplies2moveable:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)} /\
    ~((A:real^2) = (A':real^2)) /\
    ~((B:real^2) = (B':real^2)) /\
    ~((C:real^2) = (C':real^2))
    ==> (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
        (B:real^2)
        (A':real^2)
        (B':real^2) \/
        (move2Cond:real^2->real^2->real^2->real^2->bool) (B:real^2)
        (C:real^2)
        (B':real^2)
        (C':real^2) [1]
proof
  !(A:real^2) (A':real^2) (B:real^2) (C:real^2) (B':real^2) (C':real^2).
      ~((C:real^2) = (C':real^2))
      ==> ~((B:real^2) = (B':real^2))
      ==> ~((A:real^2) = (A':real^2))
      ==> ~(collinear:(real^2->bool)->bool)
           {(A':real^2), (B':real^2), (C':real^2)}
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
          (B:real^2)
          (A':real^2)
          (B':real^2) \/
          (move2Cond:real^2->real^2->real^2->real^2->bool) (B:real^2)
          (C:real^2)
          (B':real^2)
          (C':real^2) [2]
  proof
    let A A' B C B' C' be real^2;
    assume ~((C:real^2) = (C':real^2)) [3];
    assume ~((B:real^2) = (B':real^2)) [4];
    assume ~((A:real^2) = (A':real^2)) [5];
    assume ~(collinear:(real^2->bool)->bool)
            {(A':real^2), (B':real^2), (C':real^2)} [6];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [7];
    {(A:real^2), (B:real^2), (B':real^2)} SUBSET
    {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
    {(B:real^2), (B':real^2), (C:real^2)} SUBSET
    {(B:real^2), (C:real^2), (B':real^2), (C':real^2)}
    ==> (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2) (B:real^2)
    (A':real^2)
    (B':real^2) \/
    (move2Cond:real^2->real^2->real^2->real^2->bool) (B:real^2) (C:real^2)
    (B':real^2)
    (C':real^2) [8]
    proof
      assume {(A:real^2), (B:real^2), (B':real^2)} SUBSET
             {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
             {(B:real^2), (B':real^2), (C:real^2)} SUBSET
             {(B:real^2), (C:real^2), (B':real^2), (C':real^2)} [9];
      ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
       (B:real^2)
       (A':real^2)
       (B':real^2) /\
      ~(move2Cond:real^2->real^2->real^2->real^2->bool) (B:real^2)
       (C:real^2)
       (B':real^2)
       (C':real^2)
      ==> (F:bool) [10]
      proof
        assume ~(move2Cond:real^2->real^2->real^2->real^2->bool)
                (A:real^2)
                (B:real^2)
                (A':real^2)
                (B':real^2) /\
               ~(move2Cond:real^2->real^2->real^2->real^2->bool)
                (B:real^2)
                (C:real^2)
                (B':real^2)
                (C':real^2) [11];
        (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(B:real^2), (C:real^2), (B':real^2), (C':real^2)}
        ==> (F:bool) [12]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(B:real^2), (C:real^2), (B':real^2), (C':real^2)} [13];
          (collinear:(real^2->bool)->bool)
          {(A:real^2), (B:real^2), (C:real^2)}
          ==> (F:bool) [14]
          proof
            assume (collinear:(real^2->bool)->bool)
                   {(A:real^2), (B:real^2), (C:real^2)} [15];
          qed
            by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "H2a"; "H2b"; "H2c"; "3subset4"; "Con"; ""; ""] (so (HYP MESON_TAC "H1 H1'" [])),7,6,5,4,3,9,11,13,15;
        qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2a"; "H2b"; "H2c"; "3subset4"; "Con"; ""] 1 (SUBGOAL_TAC "" (parse_term "collinear {(A:real^2),B,C}")
  [so
     (HYP MESON_TAC "3subset4 H2a H2b H2c"
        [COLLINEAR_SUBSET; COLLINEAR_3_TRANS])]),7,6,5,4,3,9,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2a"; "H2b"; "H2c"; "3subset4"; "Con"] 1 (SUBGOAL_TAC ""
  (parse_term "collinear {(A:real^2),B,A',B'} /\\ collinear {B,C,B',C'}")
  [so
     (HYP MESON_TAC "H1 H1' H2a H2b H2c"
        [collinearSymmetry; NotMove2ImpliesCollinear])]),7,6,5,4,3,9,11,12;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2a"; "H2b"; "H2c"; "3subset4"] 1 (raa "Con" (parse_term "~move2Cond A B A' B'  /\\\n  ~move2Cond B C B' C'")
  (HYP MESON_TAC "Con" [])),7,6,5,4,3,9,10;
  qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "H2a"; "H2b"; "H2c"] 1 (SUBGOAL_TAC "3subset4"
  (parse_term
     "{(A:real^2),B,B'} SUBSET {A,B,A',B'} /\\ {B,B',C} SUBSET {B,C,B',C'}")
  [SET_TAC []]),7,6,5,4,3,8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B' C'; H1 H1' H2a H2b H2c"),2;
|miz}));;

let SameCdiffAB = Miz3_inline.prove
 (`!A B C A' B' C'.  ~collinear {A,B,C} /\ ~collinear {A',B',C'} ==>
 C = C' /\ ~(A = A') /\ ~(B = B') ==>
  ? Y. reachableN (A,B,C) (Y,B',C') 2  \/ reachableN (A,B,C) (A',B',Y) 4`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:343:4:SameCdiffAB:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)}
    ==> (C:real^2) = (C':real^2) /\
        ~((A:real^2) = (A':real^2)) /\
        ~((B:real^2) = (B':real^2))
    ==> (?(Y:real^2).
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((Y:real^2),(B':real^2),(C':real^2))
             2 \/
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))
             4) [1]
proof
  !(C':real^2) (A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
      (C:real^2) = (C':real^2) /\
      ~((A:real^2) = (A':real^2)) /\
      ~((B:real^2) = (B':real^2))
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)} /\
          ~(collinear:(real^2->bool)->bool)
           {(A':real^2), (B':real^2), (C':real^2)}
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((Y:real^2),(B':real^2),(C':real^2))
               2 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [2]
  proof
    let C' A B C A' B' be real^2;
    assume (C:real^2) = (C':real^2) /\
           ~((A:real^2) = (A':real^2)) /\
           ~((B:real^2) = (B':real^2)) [3];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} /\
           ~(collinear:(real^2->bool)->bool)
            {(A':real^2), (B':real^2), (C':real^2)} [4];
    {(B:real^2), (B':real^2), (A:real^2)} SUBSET
    {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
    {(A:real^2), (B:real^2), (C:real^2)} SUBSET
    {(B:real^2), (B':real^2), (A:real^2), (C:real^2)}
    ==> (?(Y:real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((Y:real^2),(B':real^2),(C':real^2))
    2 \/
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(Y:real^2))
    4) [5]
    proof
      assume {(B:real^2), (B':real^2), (A:real^2)} SUBSET
             {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} /\
             {(A:real^2), (B:real^2), (C:real^2)} SUBSET
             {(B:real^2), (B':real^2), (A:real^2), (C:real^2)} [6];
      ~(collinear:(real^2->bool)->bool)
       {(C:real^2), (B:real^2), (B':real^2)}
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((Y:real^2),(B':real^2),(C':real^2))
               2 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [7]
      proof
        assume ~(collinear:(real^2->bool)->bool)
                {(C:real^2), (B:real^2), (B':real^2)} [8];
        !(X:real^2).
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B:real^2),(C:real^2),(A:real^2))
            ((B:real^2),(C:real^2),(X:real^2)) /\
            (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
            ((B:real^2),(C:real^2),(X:real^2))
            ((B':real^2),(C':real^2),(X:real^2))
            ==> (?(Y:real^2).
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((Y:real^2),(B':real^2),(C':real^2))
                     2 \/
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(Y:real^2))
                     4) [9]
        proof
          let X be real^2;
          assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B:real^2),(C:real^2),(A:real^2))
                 ((B:real^2),(C:real^2),(X:real^2)) /\
                 (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                 ((B:real^2),(C:real^2),(X:real^2))
                 ((B':real^2),(C':real^2),(X:real^2)) [10];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H2"; "easy_set"; "Ncol"; "BCX"] (HYP MESON_TAC "BCX" [reachableN_Two; reachableNSymmetry]),4,3,6,8,10;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H2"; "easy_set"; "Ncol"] 1 (exec_tactic "consider \"X such that\"\n  (parse_term \"move (B,C,A) (B,C,X) /\\\\ move (B,C,X) (B',C',X)\")\n  [so (HYP MESON_TAC \"easy_set H1 H2\" [collinearSymmetry; Basic2move_THM])]\n  \"BCX\""),4,3,6,8,9;
      (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
      (B:real^2)
      (A':real^2)
      (B':real^2)
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((Y:real^2),(B':real^2),(C':real^2))
               2 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [11]
      proof
        assume (move2Cond:real^2->real^2->real^2->real^2->bool)
               (A:real^2)
               (B:real^2)
               (A':real^2)
               (B':real^2) [12];
      qed
        by MIZ3_HOL_CONTEXT ["H1"; "H2"; "easy_set"; "move"] (so (HYP MESON_TAC "H1" [FourStepMoveABBAreach])),4,3,6,12;
      (collinear:(real^2->bool)->bool)
      {(C:real^2), (B:real^2), (B':real^2)} /\
      ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
       (B:real^2)
       (A':real^2)
       (B':real^2)
      ==> (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((Y:real^2),(B':real^2),(C':real^2))
               2 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4) [13]
      proof
        assume (collinear:(real^2->bool)->bool)
               {(C:real^2), (B:real^2), (B':real^2)} /\
               ~(move2Cond:real^2->real^2->real^2->real^2->bool)
                (A:real^2)
                (B:real^2)
                (A':real^2)
                (B':real^2) [14];
        (collinear:(real^2->bool)->bool)
        {(B:real^2), (B':real^2), (A:real^2)} /\
        (collinear:(real^2->bool)->bool)
        {(B:real^2), (B':real^2), (C:real^2)}
        ==> (?(Y:real^2).
                 (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                 ((A:real^2),(B:real^2),(C:real^2))
                 ((Y:real^2),(B':real^2),(C':real^2))
                 2 \/
                 (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                 ((A:real^2),(B:real^2),(C:real^2))
                 ((A':real^2),(B':real^2),(Y:real^2))
                 4) [15]
        proof
          assume (collinear:(real^2->bool)->bool)
                 {(B:real^2), (B':real^2), (A:real^2)} /\
                 (collinear:(real^2->bool)->bool)
                 {(B:real^2), (B':real^2), (C:real^2)} [16];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H2"; "easy_set"; "col_Nmove"; ""] (so (HYP MESON_TAC "H2 easy_set H1" [COLLINEAR_4_3; COLLINEAR_SUBSET])),4,3,6,14,16;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H2"; "easy_set"; "col_Nmove"] 1 (SUBGOAL_TAC ""
  (parse_term "collinear {(B:real^2),B',A} /\\ collinear {B,B',C}")
  [so
     (HYP MESON_TAC "H1 H2 easy_set"
        [NotMove2ImpliesCollinear; COLLINEAR_SUBSET; collinearSymmetry])]),4,3,6,14,15;
    qed
      by MIZ3_HOL_BRANCHES ["H1"; "H2"; "easy_set"] 3 (exec_tactic "cases \"Ncol | move | col_Nmove\"\n  (parse_term\n     \"~collinear {C,B,B'}  \\\\/\\n  move2Cond A B A' B'  \\\\/\\n  collinear {C,B,B'} /\\\\ ~move2Cond A B A' B'\")\n  [MESON_TAC []]"),4,3,6,7,11,13;
  qed by MIZ3_HOL_BRANCHES ["H1"; "H2"] 1 (SUBGOAL_TAC "easy_set"
  (parse_term
     "{B,B',(A:real^2)} SUBSET {A,B,A',B'}  /\\  {A,B,C} SUBSET {B,B',A,C}")
  [SET_TAC []]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B' C'; H1; H2"),2;
|miz}));;

let FourMovesToCorrectTwo = Miz3_inline.prove
 (`!A B C A' B' C'. ~collinear {A,B,C} /\ ~collinear {A',B',C'} ==>
  ? n. n < 5 /\ ? Y. reachableN (A,B,C) (A',B',Y) n  \/
  reachableN (A,B,C) (A',Y,C') n  \/ reachableN (A,B,C) (Y,B',C') n`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:363:4:FourMovesToCorrectTwo:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)}
    ==> (?(n:num).
             (n:num) < 5 /\
             (?(Y:real^2).
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(B':real^2),(Y:real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(Y:real^2),(C':real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((Y:real^2),(B':real^2),(C':real^2))
                  (n:num))) [1]
proof
  !(A':real^2) (A:real^2) (B:real^2) (C:real^2) (B':real^2) (C':real^2).
      ~(collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (C:real^2)} /\
      ~(collinear:(real^2->bool)->bool)
       {(A':real^2), (B':real^2), (C':real^2)}
      ==> (?(n:num).
               (n:num) < 5 /\
               (?(Y:real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((A':real^2),(B':real^2),(Y:real^2))
                    (n:num) \/
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((A':real^2),(Y:real^2),(C':real^2))
                    (n:num) \/
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((Y:real^2),(B':real^2),(C':real^2))
                    (n:num))) [2]
  proof
    let A' A B C B' C' be real^2;
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} /\
           ~(collinear:(real^2->bool)->bool)
            {(A':real^2), (B':real^2), (C':real^2)} [3];
    ~(collinear:(real^2->bool)->bool) {(B:real^2), (C:real^2), (A:real^2)} /\
    ~(collinear:(real^2->bool)->bool) {(B':real^2), (C':real^2), (A':real^2)} /\
    ~(collinear:(real^2->bool)->bool) {(C:real^2), (A:real^2), (B:real^2)} /\
    ~(collinear:(real^2->bool)->bool) {(C':real^2), (A':real^2), (B':real^2)}
    ==> (?(n:num).
    (n:num) < 5 /\
    (?(Y:real^2).
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((A:real^2),(B:real^2),(C:real^2))
        ((A':real^2),(B':real^2),(Y:real^2))
        (n:num) \/
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((A:real^2),(B:real^2),(C:real^2))
        ((A':real^2),(Y:real^2),(C':real^2))
        (n:num) \/
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((A:real^2),(B:real^2),(C:real^2))
        ((Y:real^2),(B':real^2),(C':real^2))
        (n:num))) [4]
    proof
      assume ~(collinear:(real^2->bool)->bool)
              {(B:real^2), (C:real^2), (A:real^2)} /\
             ~(collinear:(real^2->bool)->bool)
              {(B':real^2), (C':real^2), (A':real^2)} /\
             ~(collinear:(real^2->bool)->bool)
              {(C:real^2), (A:real^2), (B:real^2)} /\
             ~(collinear:(real^2->bool)->bool)
              {(C':real^2), (A':real^2), (B':real^2)} [5];
      0 < 5 /\ 2 < 5 /\ 3 < 5 /\ 4 < 5
      ==> (?(n:num).
               (n:num) < 5 /\
               (?(Y:real^2).
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((A':real^2),(B':real^2),(Y:real^2))
                    (n:num) \/
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((A':real^2),(Y:real^2),(C':real^2))
                    (n:num) \/
                    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((Y:real^2),(B':real^2),(C':real^2))
                    (n:num))) [6]
      proof
        assume 0 < 5 /\ 2 < 5 /\ 3 < 5 /\ 4 < 5 [7];
        (A:real^2) = (A':real^2) /\
        (B:real^2) = (B':real^2) /\
        (C:real^2) = (C':real^2) \/
        (A:real^2) = (A':real^2) /\
        (B:real^2) = (B':real^2) /\
        ~((C:real^2) = (C':real^2)) \/
        (A:real^2) = (A':real^2) /\
        ~((B:real^2) = (B':real^2)) /\
        (C:real^2) = (C':real^2) \/
        ~((A:real^2) = (A':real^2)) /\
        (B:real^2) = (B':real^2) /\
        (C:real^2) = (C':real^2)
        ==> (?(n:num).
                 (n:num) < 5 /\
                 (?(Y:real^2).
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(B':real^2),(Y:real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(Y:real^2),(C':real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((Y:real^2),(B':real^2),(C':real^2))
                      (n:num))) [8]
        proof
          assume (A:real^2) = (A':real^2) /\
                 (B:real^2) = (B':real^2) /\
                 (C:real^2) = (C':real^2) \/
                 (A:real^2) = (A':real^2) /\
                 (B:real^2) = (B':real^2) /\
                 ~((C:real^2) = (C':real^2)) \/
                 (A:real^2) = (A':real^2) /\
                 ~((B:real^2) = (B':real^2)) /\
                 (C:real^2) = (C':real^2) \/
                 ~((A:real^2) = (A':real^2)) /\
                 (B:real^2) = (B':real^2) /\
                 (C:real^2) = (C':real^2) [9];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "easy_arith"; "case01"] (so (HYP MESON_TAC "easy_arith" [reachableN_CLAUSES])),3,5,7,9;
        (A:real^2) = (A':real^2) /\
        ~((B:real^2) = (B':real^2)) /\
        ~((C:real^2) = (C':real^2)) \/
        ~((A:real^2) = (A':real^2)) /\
        (B:real^2) = (B':real^2) /\
        ~((C:real^2) = (C':real^2)) \/
        ~((A:real^2) = (A':real^2)) /\
        ~((B:real^2) = (B':real^2)) /\
        (C:real^2) = (C':real^2)
        ==> (?(n:num).
                 (n:num) < 5 /\
                 (?(Y:real^2).
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(B':real^2),(Y:real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(Y:real^2),(C':real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((Y:real^2),(B':real^2),(C':real^2))
                      (n:num))) [10]
        proof
          assume (A:real^2) = (A':real^2) /\
                 ~((B:real^2) = (B':real^2)) /\
                 ~((C:real^2) = (C':real^2)) \/
                 ~((A:real^2) = (A':real^2)) /\
                 (B:real^2) = (B':real^2) /\
                 ~((C:real^2) = (C':real^2)) \/
                 ~((A:real^2) = (A':real^2)) /\
                 ~((B:real^2) = (B':real^2)) /\
                 (C:real^2) = (C':real^2) [11];
        qed
          by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "easy_arith"; "case2"] (so (HYP MESON_TAC "H1 H1' easy_arith" [SameCdiffAB; reachableNSymmetry])),3,5,7,11;
        ~((A:real^2) = (A':real^2)) /\
        ~((B:real^2) = (B':real^2)) /\
        ~((C:real^2) = (C':real^2))
        ==> (?(n:num).
                 (n:num) < 5 /\
                 (?(Y:real^2).
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(B':real^2),(Y:real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((A':real^2),(Y:real^2),(C':real^2))
                      (n:num) \/
                      (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                      ((A:real^2),(B:real^2),(C:real^2))
                      ((Y:real^2),(B':real^2),(C':real^2))
                      (n:num))) [12]
        proof
          assume ~((A:real^2) = (A':real^2)) /\
                 ~((B:real^2) = (B':real^2)) /\
                 ~((C:real^2) = (C':real^2)) [13];
          ?(Y:real^2).
              (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
              ((A:real^2),(B:real^2),(C:real^2))
              ((A':real^2),(B':real^2),(Y:real^2))
              4 \/
              (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
              ((A:real^2),(B:real^2),(C:real^2))
              ((A':real^2),(Y:real^2),(C':real^2))
              4 \/
              (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
              ((A:real^2),(B:real^2),(C:real^2))
              ((Y:real^2),(B':real^2),(C':real^2))
              4 [14] by MIZ3_HOL_CONTEXT ["H1"; "H1'"; "easy_arith"; "case3"] (so
  (HYP MESON_TAC "H1  H1'"
     [DistinctImplies2moveable;
     FourStepMoveABBAreach;
     reachableNSymmetry;
     reachableN_Four])),3,5,7,13;
          4 < 5 /\
          (?(Y:real^2).
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(Y:real^2))
               4 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(Y:real^2),(C':real^2))
               4 \/
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((Y:real^2),(B':real^2),(C':real^2))
               4) [15]
            by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "easy_arith"; "case3"] 1 (HYP SIMP_TAC "easy_arith" []),3,5,7,13,14;
        qed
          by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "easy_arith"; "case3"] 1 (EXISTS_TAC (parse_term "4")),3,5,7,13,15;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H1'"; "easy_arith"] 3 (exec_tactic "cases \"case01 | case2 | case3\"\n  (parse_term\n     \"((A:real^2) = A' /\\\\ (B:real^2) = B' /\\\\ (C:real^2) = C'  \\\\/\\n  A = A' /\\\\ B = B' /\\\\ ~(C = C')  \\\\/  A = A' /\\\\ ~(B = B') /\\\\ C = C' \\\\/\\n  ~(A = A') /\\\\ B = B' /\\\\ C = C')  \\\\/\\n  (A = A' /\\\\ ~(B = B') /\\\\ ~(C = C')  \\\\/\\n  ~(A = A') /\\\\ B = B' /\\\\ ~(C = C')  \\\\/  ~(A = A') /\\\\ ~(B = B') /\\\\ C = C')  \\\\/\\n  ~(A = A') /\\\\ ~(B = B') /\\\\ ~(C = C')\")\n  [MESON_TAC []]"),3,5,7,8,10,12;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H1'"] 1 (SUBGOAL_TAC "easy_arith" (parse_term "0 < 5 /\\ 2 < 5 /\\ 3 < 5 /\\ 4 < 5")
  [ARITH_TAC]),3,5,6;
  qed by MIZ3_HOL_BRANCHES ["H1"] 1 (SUBGOAL_TAC "H1'"
  (parse_term
     "~collinear {B,C,(A:real^2)} /\\\n  ~collinear{B',C',(A':real^2)} /\\ ~collinear {C,A,B} /\\ ~collinear {C',A',B'}")
  [HYP MESON_TAC "H1" [collinearSymmetry]]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B' C'; H1"),2;
|miz}));;

let CorrectFinalPoint = Miz3_inline.prove
 (`oriented_area (A,B,C) = oriented_area (A,B,C') ==>
  move (A,B,C) (A,B,C')`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:386:4:CorrectFinalPoint:0", {miz|parameter C A B C' be real^2;
oriented_area (A,B,C) = oriented_area (A,B,C')
==> move (A,B,C) (A,B,C') by (REWRITE_TAC [move; oriented_area; COLLINEAR_3_2Dzero] THEN VEC2_TAC);
|miz}));;

let FiveMovesOrLess = Miz3_inline.prove
 (`!A B C A' B' C'. ~collinear {A,B,C} ==>
  oriented_area (A,B,C) = oriented_area (A',B',C') ==>
  ? n. n <= 5 /\ reachableN (A,B,C) (A',B',C') n`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:391:4:FiveMovesOrLess:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)}
    ==> (oriented_area:real^2#real^2#real^2->real)
        ((A:real^2),(B:real^2),(C:real^2)) =
        (oriented_area:real^2#real^2#real^2->real)
        ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(n:num).
             (n:num) <= 5 /\
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(C':real^2))
             (n:num)) [1]
proof
  !(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
      (oriented_area:real^2#real^2#real^2->real)
      ((A:real^2),(B:real^2),(C:real^2)) =
      (oriented_area:real^2#real^2#real^2->real)
      ((A':real^2),(B':real^2),(C':real^2))
      ==> ~(collinear:(real^2->bool)->bool)
           {(A:real^2), (B:real^2), (C:real^2)}
      ==> (?(n:num).
               (n:num) <= 5 /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(C':real^2))
               (n:num)) [2]
  proof
    let A B C A' B' C' be real^2;
    assume (oriented_area:real^2#real^2#real^2->real)
           ((A:real^2),(B:real^2),(C:real^2)) =
           (oriented_area:real^2#real^2#real^2->real)
           ((A':real^2),(B':real^2),(C':real^2)) [3];
    assume ~(collinear:(real^2->bool)->bool)
            {(A:real^2), (B:real^2), (C:real^2)} [4];
    ~(collinear:(real^2->bool)->bool) {(A':real^2), (B':real^2), (C':real^2)}
    ==> (?(n:num).
    (n:num) <= 5 /\
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    (n:num)) [5]
    proof
      assume ~(collinear:(real^2->bool)->bool)
              {(A':real^2), (B':real^2), (C':real^2)} [6];
      ~((A:real^2) = (B:real^2)) /\
      ~((A:real^2) = (C:real^2)) /\
      ~((B:real^2) = (C:real^2)) /\
      ~((A':real^2) = (B':real^2)) /\
      ~((A':real^2) = (C':real^2)) /\
      ~((B':real^2) = (C':real^2))
      ==> (?(n:num).
               (n:num) <= 5 /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(C':real^2))
               (n:num)) [7]
      proof
        assume ~((A:real^2) = (B:real^2)) /\
               ~((A:real^2) = (C:real^2)) /\
               ~((B:real^2) = (C:real^2)) /\
               ~((A':real^2) = (B':real^2)) /\
               ~((A':real^2) = (C':real^2)) /\
               ~((B':real^2) = (C':real^2)) [8];
        !(Y:real^2) (n:num).
            (n:num) < 5 /\
            ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))
             (n:num) \/
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(Y:real^2),(C':real^2))
             (n:num) \/
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((Y:real^2),(B':real^2),(C':real^2))
             (n:num))
            ==> (?(n:num).
                     (n:num) <= 5 /\
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(C':real^2))
                     (n:num)) [9]
        proof
          let Y be real^2;
          let n be num;
          assume (n:num) < 5 /\
                 ((reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(B':real^2),(Y:real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(Y:real^2),(C':real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((Y:real^2),(B':real^2),(C':real^2))
                  (n:num)) [10];
          (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
          ((A:real^2),(B:real^2),(C:real^2))
          ((A':real^2),(B':real^2),(Y:real^2))
          (n:num)
          ==> (?(n:num).
                   (n:num) <= 5 /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(B':real^2),(C':real^2))
                   (n:num)) [11]
          proof
            assume (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(B':real^2),(Y:real^2))
                   (n:num) [12];
            (oriented_area:real^2#real^2#real^2->real)
            ((A':real^2),(B':real^2),(Y:real^2)) =
            (oriented_area:real^2#real^2#real^2->real)
            ((A':real^2),(B':real^2),(C':real^2))
            ==> (?(n:num).
                     (n:num) <= 5 /\
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(C':real^2))
                     (n:num)) [13]
            proof
              assume (oriented_area:real^2#real^2#real^2->real)
                     ((A':real^2),(B':real^2),(Y:real^2)) =
                     (oriented_area:real^2#real^2#real^2->real)
                     ((A':real^2),(B':real^2),(C':real^2)) [14];
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              ((A':real^2),(B':real^2),(Y:real^2))
              ((A':real^2),(B':real^2),(C':real^2))
              ==> (?(n:num).
                       (n:num) <= 5 /\
                       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                       ((A:real^2),(B:real^2),(C:real^2))
                       ((A':real^2),(B':real^2),(C':real^2))
                       (n:num)) [15]
              proof
                assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A':real^2),(B':real^2),(Y:real^2))
                       ((A':real^2),(B':real^2),(C':real^2)) [16];
              qed
                by MIZ3_HOL_CONTEXT ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'B'Y"; ""; ""] (so (HYP MESON_TAC "A'B'Y 2Correct" [reachableN_CLAUSES; LE_SUC_LT])),4,3,6,8,10,12,14,16;
            qed
              by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'B'Y"; ""] 1 (SUBGOAL_TAC "" (parse_term "move (A',B',Y) (A',B',C')")
  [so (HYP MESON_TAC "Distinct" [CorrectFinalPoint])]),4,3,6,8,10,12,14,15;
          qed
            by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'B'Y"] 1 (SUBGOAL_TAC ""
  (parse_term "oriented_area (A',B',Y) = oriented_area (A',B',C')")
  [so (HYP MESON_TAC "H2" [ReachLemma; reachableInvariant])]),4,3,6,8,10,12,13;
          (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
          ((A:real^2),(B:real^2),(C:real^2))
          ((A':real^2),(Y:real^2),(C':real^2))
          (n:num)
          ==> (?(n:num).
                   (n:num) <= 5 /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(B':real^2),(C':real^2))
                   (n:num)) [17]
          proof
            assume (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(Y:real^2),(C':real^2))
                   (n:num) [18];
            (oriented_area:real^2#real^2#real^2->real)
            ((A':real^2),(C':real^2),(Y:real^2)) =
            (oriented_area:real^2#real^2#real^2->real)
            ((A':real^2),(C':real^2),(B':real^2))
            ==> (?(n:num).
                     (n:num) <= 5 /\
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(C':real^2))
                     (n:num)) [19]
            proof
              assume (oriented_area:real^2#real^2#real^2->real)
                     ((A':real^2),(C':real^2),(Y:real^2)) =
                     (oriented_area:real^2#real^2#real^2->real)
                     ((A':real^2),(C':real^2),(B':real^2)) [20];
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              ((A':real^2),(Y:real^2),(C':real^2))
              ((A':real^2),(B':real^2),(C':real^2))
              ==> (?(n:num).
                       (n:num) <= 5 /\
                       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                       ((A:real^2),(B:real^2),(C:real^2))
                       ((A':real^2),(B':real^2),(C':real^2))
                       (n:num)) [21]
              proof
                assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((A':real^2),(Y:real^2),(C':real^2))
                       ((A':real^2),(B':real^2),(C':real^2)) [22];
              qed
                by MIZ3_HOL_CONTEXT ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'YC'"; ""; ""] (so (HYP MESON_TAC "A'YC' 2Correct" [reachableN_CLAUSES; LE_SUC_LT])),4,3,6,8,10,18,20,22;
            qed
              by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'YC'"; ""] 1 (SUBGOAL_TAC "" (parse_term "move (A',Y,C') (A',B',C')")
  [so (HYP MESON_TAC "Distinct" [CorrectFinalPoint; moveSymmetry])]),4,3,6,8,10,18,20,21;
          qed
            by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "A'YC'"] 1 (SUBGOAL_TAC ""
  (parse_term "oriented_area (A',C',Y) = oriented_area (A',C',B')")
  [so
     (HYP MESON_TAC "H2"
        [ReachLemma; reachableInvariant; oriented_areaSymmetry])]),4,3,6,8,10,18,19;
          (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
          ((A:real^2),(B:real^2),(C:real^2))
          ((Y:real^2),(B':real^2),(C':real^2))
          (n:num)
          ==> (?(n:num).
                   (n:num) <= 5 /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(B':real^2),(C':real^2))
                   (n:num)) [23]
          proof
            assume (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((Y:real^2),(B':real^2),(C':real^2))
                   (n:num) [24];
            (oriented_area:real^2#real^2#real^2->real)
            ((B':real^2),(C':real^2),(Y:real^2)) =
            (oriented_area:real^2#real^2#real^2->real)
            ((B':real^2),(C':real^2),(A':real^2))
            ==> (?(n:num).
                     (n:num) <= 5 /\
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(C':real^2))
                     (n:num)) [25]
            proof
              assume (oriented_area:real^2#real^2#real^2->real)
                     ((B':real^2),(C':real^2),(Y:real^2)) =
                     (oriented_area:real^2#real^2#real^2->real)
                     ((B':real^2),(C':real^2),(A':real^2)) [26];
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              ((Y:real^2),(B':real^2),(C':real^2))
              ((A':real^2),(B':real^2),(C':real^2))
              ==> (?(n:num).
                       (n:num) <= 5 /\
                       (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                       ((A:real^2),(B:real^2),(C:real^2))
                       ((A':real^2),(B':real^2),(C':real^2))
                       (n:num)) [27]
              proof
                assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                       ((Y:real^2),(B':real^2),(C':real^2))
                       ((A':real^2),(B':real^2),(C':real^2)) [28];
              qed
                by MIZ3_HOL_CONTEXT ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "YB'C'"; ""; ""] (so (HYP MESON_TAC "YB'C' 2Correct" [reachableN_CLAUSES; LE_SUC_LT])),4,3,6,8,10,24,26,28;
            qed
              by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "YB'C'"; ""] 1 (SUBGOAL_TAC "" (parse_term "move (Y,B',C') (A',B',C')")
  [so (HYP MESON_TAC "Distinct" [CorrectFinalPoint; moveSymmetry])]),4,3,6,8,10,24,26,27;
          qed
            by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"; "YB'C'"] 1 (SUBGOAL_TAC ""
  (parse_term "oriented_area (B',C',Y) = oriented_area (B',C',A')")
  [so
     (HYP MESON_TAC "H2"
        [ReachLemma; reachableInvariant; oriented_areaSymmetry])]),4,3,6,8,10,24,25;
        qed
          by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"; "2Correct"] 3 (exec_tactic "cases \"A'B'Y | A'YC' | YB'C'\"\n  (parse_term\n     \"reachableN (A,B,C) (A',B',Y) n  \\\\/\\n  reachableN (A,B,C) (A',Y,C') n  \\\\/\\n  reachableN (A,B,C) (Y,B',C') n\")\n  [HYP MESON_TAC \"2Correct\" []]"),4,3,6,8,10,11,17,23;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"; "Distinct"] 1 (exec_tactic "consider \"n Y such that\"\n  (parse_term\n     \"n < 5 /\\\\ (reachableN (A,B,C) (A',B',Y) n \\\\/\\n  reachableN (A,B,C) (A',Y,C') n \\\\/ reachableN (A,B,C) (Y,B',C') n)\")\n  [HYP MESON_TAC \"H1 H1'\" [FourMovesToCorrectTwo]] \"2Correct\""),4,3,6,8,9;
    qed by MIZ3_HOL_BRANCHES ["H1"; "H2"; "H1'"] 1 (SUBGOAL_TAC "Distinct"
  (parse_term
     "~((A:real^2) = B) /\\ ~(A = C) /\\ ~(B = C) /\\\n  ~((A':real^2) = B') /\\ ~(A' = C') /\\ ~(B' = C')")
  [so (HYP MESON_TAC "H1" [Noncollinear_3ImpliesDistinct])]),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES ["H1"; "H2"] 1 (SUBGOAL_TAC "H1'" (parse_term "~collinear {(A':real^2),B',C'}")
  [HYP MESON_TAC "H1 H2" [ORIENTED_AREA_COLLINEAR_CONG]]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!A B C A' B' C'; H1; H2"),2;
|miz}));;

let NOTENOUGH_4 = Miz3_inline.prove
 (`?p0 p4. oriented_area p0 = oriented_area p4 /\ ~reachableN p0 p4 4`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:425:4:NOTENOUGH_4:0", {miz|?(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
    (oriented_area:real^2#real^2#real^2->real)
    (p0:real^2#real^2#real^2) =
    (oriented_area:real^2#real^2#real^2->real)
    (p4:real^2#real^2#real^2) /\
    ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
     (p0:real^2#real^2#real^2)
     (p4:real^2#real^2#real^2)
     4 [1]
proof
  !(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
      (p0:real^2#real^2#real^2) =
      (vector:(real)list->real^2)
      [(real_of_num:num->real)0; (real_of_num:num->real)0],
      (vector:(real)list->real^2)
      [(real_of_num:num->real)0; (real_of_num:num->real)1],
      (vector:(real)list->real^2)
      [(real_of_num:num->real)1; (real_of_num:num->real)0] /\
      (p4:real^2#real^2#real^2) =
      (vector:(real)list->real^2)
      [(real_of_num:num->real)1; (real_of_num:num->real)1],
      (vector:(real)list->real^2)
      [(real_of_num:num->real)1; (real_of_num:num->real)2],
      (vector:(real)list->real^2)
      [(real_of_num:num->real)2; (real_of_num:num->real)1]
      ==> (?(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
               (oriented_area:real^2#real^2#real^2->real)
               (p0:real^2#real^2#real^2) =
               (oriented_area:real^2#real^2#real^2->real)
               (p4:real^2#real^2#real^2) /\
               ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                (p0:real^2#real^2#real^2)
                (p4:real^2#real^2#real^2)
                4) [2]
  proof
    let p0 p4 be real^2#real^2#real^2;
    assume (p0:real^2#real^2#real^2) =
           (vector:(real)list->real^2)
           [(real_of_num:num->real)0; (real_of_num:num->real)0],
           (vector:(real)list->real^2)
           [(real_of_num:num->real)0; (real_of_num:num->real)1],
           (vector:(real)list->real^2)
           [(real_of_num:num->real)1; (real_of_num:num->real)0] /\
           (p4:real^2#real^2#real^2) =
           (vector:(real)list->real^2)
           [(real_of_num:num->real)1; (real_of_num:num->real)1],
           (vector:(real)list->real^2)
           [(real_of_num:num->real)1; (real_of_num:num->real)2],
           (vector:(real)list->real^2)
           [(real_of_num:num->real)2; (real_of_num:num->real)1] [3];
    (oriented_area:real^2#real^2#real^2->real) (p0:real^2#real^2#real^2) =
    (oriented_area:real^2#real^2#real^2->real) (p4:real^2#real^2#real^2)
    ==> (?(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
    (oriented_area:real^2#real^2#real^2->real) (p0:real^2#real^2#real^2) =
    (oriented_area:real^2#real^2#real^2->real) (p4:real^2#real^2#real^2) /\
    ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p0:real^2#real^2#real^2)
    (p4:real^2#real^2#real^2)
    4) [4]
    proof
      assume (oriented_area:real^2#real^2#real^2->real)
             (p0:real^2#real^2#real^2) =
             (oriented_area:real^2#real^2#real^2->real)
             (p4:real^2#real^2#real^2) [5];
      ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
       (p0:real^2#real^2#real^2)
       (p4:real^2#real^2#real^2)
       4
      ==> (?(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
               (oriented_area:real^2#real^2#real^2->real)
               (p0:real^2#real^2#real^2) =
               (oriented_area:real^2#real^2#real^2->real)
               (p4:real^2#real^2#real^2) /\
               ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                (p0:real^2#real^2#real^2)
                (p4:real^2#real^2#real^2)
                4) [6]
      proof
        assume ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                (p0:real^2#real^2#real^2)
                (p4:real^2#real^2#real^2)
                4 [7];
      qed
        by MIZ3_HOL_CONTEXT ["p04Def"; "equal_areas"; ""] (so (HYP MESON_TAC "equal_areas" [])),3,5,7;
    qed by MIZ3_HOL_BRANCHES ["p04Def"; "equal_areas"] 1 (SUBGOAL_TAC "" (parse_term "~reachableN p0 p4 4")
  [then_
     (HYP REWRITE_TAC "p04Def"
        [reachableN_Four;
        NOT_EXISTS_THM;
        FORALL_PAIR_THM;
        move;
        COLLINEAR_3_2Dzero;
        FORALL_VECTOR_2]) VEC2_TAC]),3,5,6;
  qed by MIZ3_HOL_BRANCHES ["p04Def"] 1 (SUBGOAL_TAC "equal_areas" (parse_term "oriented_area p0 = oriented_area p4")
  [then_ (HYP REWRITE_TAC "p04Def" [oriented_area]) VEC2_TAC]),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "consider \"p0 p4 such that\"\n  (parse_term\n     \"p0:triple = vector [&0;&0],vector [&0;&1],vector [&1;&0]  /\\\\\\n  p4:triple = vector [&1;&1],vector [&1;&2],vector [&2;&1]\")\n  [MESON_TAC []] \"p04Def\""),2;
|miz}));;

let FiveMovesOrLess_STRONG = Miz3_inline.prove
 (`!A B C A' B' C'.
  oriented_area (A,B,C) = oriented_area (A',B',C') ==>
  ?n. n <= 5 /\ reachableN (A,B,C) (A',B',C') n`,
  ("@binding:Examples/inverse_bug_puzzle_tac.ml:437:4:FiveMovesOrLess_STRONG:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    (oriented_area:real^2#real^2#real^2->real)
    ((A:real^2),(B:real^2),(C:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(n:num).
             (n:num) <= 5 /\
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(C':real^2))
             (n:num)) [1]
proof
  let A B C A' B' C' be real^2;
  assume (oriented_area:real^2#real^2#real^2->real)
         ((A:real^2),(B:real^2),(C:real^2)) =
         (oriented_area:real^2#real^2#real^2->real)
         ((A':real^2),(B':real^2),(C':real^2)) [2];
  (!(X:real^2) (Y:real^2).
       (collinear:(real^2->bool)->bool)
       {(X:real^2), (Y:real^2), (Y:real^2)}) /\
  (!(A:real^2) (B:real^2) (A':real^2).
       (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
       ((A:real^2),(B:real^2),(B:real^2))
       ((A':real^2),(B:real^2),(B:real^2))) /\
  (!(A:real^2) (B:real^2) (C:real^2) (B':real^2).
       (collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (C:real^2)} /\
       (collinear:(real^2->bool)->bool)
       {(A:real^2), (B':real^2), (C:real^2)}
       ==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
           ((A:real^2),(B:real^2),(C:real^2))
           ((A:real^2),(B':real^2),(C:real^2)))
  ==> (?(n:num).
           (n:num) <= 5 /\
           (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
           ((A:real^2),(B:real^2),(C:real^2))
           ((A':real^2),(B':real^2),(C':real^2))
           (n:num)) [3]
  proof
    assume (!(X:real^2) (Y:real^2).
                (collinear:(real^2->bool)->bool)
                {(X:real^2), (Y:real^2), (Y:real^2)}) /\
           (!(A:real^2) (B:real^2) (A':real^2).
                (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                ((A:real^2),(B:real^2),(B:real^2))
                ((A':real^2),(B:real^2),(B:real^2))) /\
           (!(A:real^2) (B:real^2) (C:real^2) (B':real^2).
                (collinear:(real^2->bool)->bool)
                {(A:real^2), (B:real^2), (C:real^2)} /\
                (collinear:(real^2->bool)->bool)
                {(A:real^2), (B':real^2), (C:real^2)}
                ==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                    ((A:real^2),(B:real^2),(C:real^2))
                    ((A:real^2),(B':real^2),(C:real^2))) [4];
    ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)}
    ==> (?(n:num).
    (n:num) <= 5 /\
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    (n:num)) [5]
    proof
      assume ~(collinear:(real^2->bool)->bool)
              {(A:real^2), (B:real^2), (C:real^2)} [6];
    qed
      by MIZ3_HOL_CONTEXT ["H1"; "EZcollinear"; "ABCncol"] (so (HYP MESON_TAC "H1" [FiveMovesOrLess])),2,4,6;
    (collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)}
    ==> (?(n:num).
    (n:num) <= 5 /\
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    (n:num)) [7]
    proof
      assume (collinear:(real^2->bool)->bool)
             {(A:real^2), (B:real^2), (C:real^2)} [8];
      (collinear:(real^2->bool)->bool)
      {(A':real^2), (B':real^2), (C':real^2)}
      ==> (?(n:num).
               (n:num) <= 5 /\
               (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
               ((A:real^2),(B:real^2),(C:real^2))
               ((A':real^2),(B':real^2),(C':real^2))
               (n:num)) [9]
      proof
        assume (collinear:(real^2->bool)->bool)
               {(A':real^2), (B':real^2), (C':real^2)} [10];
        !(P1:real^2#real^2#real^2) (P2:real^2#real^2#real^2) (P3:real^2#real^2#real^2) 
            (P4:real^2#real^2#real^2).
            (P1:real^2#real^2#real^2) =
            (A:real^2),(C:real^2),(C:real^2) /\
            (P2:real^2#real^2#real^2) =
            (B':real^2),(C:real^2),(C:real^2) /\
            (P3:real^2#real^2#real^2) =
            (B':real^2),(B':real^2),(C:real^2) /\
            (P4:real^2#real^2#real^2) =
            (B':real^2),(B':real^2),(C':real^2)
            ==> (?(n:num).
                     (n:num) <= 5 /\
                     (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                     ((A:real^2),(B:real^2),(C:real^2))
                     ((A':real^2),(B':real^2),(C':real^2))
                     (n:num)) [11]
        proof
          let P1 P2 P3 P4 be real^2#real^2#real^2;
          assume (P1:real^2#real^2#real^2) =
                 (A:real^2),(C:real^2),(C:real^2) /\
                 (P2:real^2#real^2#real^2) =
                 (B':real^2),(C:real^2),(C:real^2) /\
                 (P3:real^2#real^2#real^2) =
                 (B':real^2),(B':real^2),(C:real^2) /\
                 (P4:real^2#real^2#real^2) =
                 (B':real^2),(B':real^2),(C':real^2) [12];
          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
          ((A:real^2),(B:real^2),(C:real^2))
          (P1:real^2#real^2#real^2) /\
          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
          (P1:real^2#real^2#real^2)
          (P2:real^2#real^2#real^2) /\
          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
          (P2:real^2#real^2#real^2)
          (P3:real^2#real^2#real^2) /\
          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
          (P3:real^2#real^2#real^2)
          (P4:real^2#real^2#real^2) /\
          (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
          (P4:real^2#real^2#real^2)
          ((A':real^2),(B':real^2),(C':real^2))
          ==> (?(n:num).
                   (n:num) <= 5 /\
                   (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   ((A':real^2),(B':real^2),(C':real^2))
                   (n:num)) [13]
          proof
            assume (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   ((A:real^2),(B:real^2),(C:real^2))
                   (P1:real^2#real^2#real^2) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   (P1:real^2#real^2#real^2)
                   (P2:real^2#real^2#real^2) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   (P2:real^2#real^2#real^2)
                   (P3:real^2#real^2#real^2) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   (P3:real^2#real^2#real^2)
                   (P4:real^2#real^2#real^2) /\
                   (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
                   (P4:real^2#real^2#real^2)
                   ((A':real^2),(B':real^2),(C':real^2)) [14];
          qed
            by MIZ3_HOL_CONTEXT ["H1"; "EZcollinear"; "ABCcol"; "A'B'C'col"; "P1234exist"; ""] (so (MESON_TAC [reachableN_Five; LE_REFL])),2,4,8,10,12,14;
        qed by MIZ3_HOL_BRANCHES ["H1"; "EZcollinear"; "ABCcol"; "A'B'C'col"; "P1234exist"] 1 (SUBGOAL_TAC ""
  (parse_term
     "move (A,B,C) (P1:triple)  /\\  move P1 P2  /\\\n  move P2 P3  /\\  move P3 P4  /\\  move P4 (A',B',C')")
  [HYP MESON_TAC "ABCcol A'B'C'col EZcollinear P1234exist"
     [collinearSymmetry; moveSymmetry]]),2,4,8,10,12,13;
      qed
        by MIZ3_HOL_BRANCHES ["H1"; "EZcollinear"; "ABCcol"; "A'B'C'col"] 1 (exec_tactic "consider \"P1 P2 P3 P4 such that\"\n  (parse_term\n     \"P1:triple = A,C,C  /\\\\  P2:triple = B',C,C  /\\\\  P3 = B',B',C  /\\\\\\n  P4:triple = B',B',C'\")\n  [MESON_TAC []] \"P1234exist\""),2,4,8,10,11;
    qed by MIZ3_HOL_BRANCHES ["H1"; "EZcollinear"; "ABCcol"] 1 (SUBGOAL_TAC "A'B'C'col" (parse_term "collinear {(A':real^2),B',C'}")
  [so (HYP MESON_TAC "H1" [ORIENTED_AREA_COLLINEAR_CONG])]),2,4,8,9;
  qed
    by MIZ3_HOL_BRANCHES ["H1"; "EZcollinear"] 2 (exec_tactic "cases \"ABCncol | ABCcol\"\n  (parse_term \"~collinear {(A:real^2),B,C}  \\\\/  collinear {A,B,C}\")\n  [MESON_TAC []]"),2,4,5,7;
qed by MIZ3_HOL_BRANCHES ["H1"] 1 (SUBGOAL_TAC "EZcollinear"
  (parse_term
     "(!X Y:real^2. collinear {X,Y,Y}) /\\\n  (!A B A'. move (A,B,B) (A',B,B))  /\\\n  !A B C B'. (collinear {A,B,C} /\\ collinear {A,B',C}  ==>\n  move (A,B,C) (A,B',C))")
  [then_ (REWRITE_TAC [move; COLLINEAR_3_2D]) VEC2_TAC]),2,3;
|miz}));;

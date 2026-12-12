(* ========================================================================= *)
(* Complex numbers and quaternions in the geometric algebra theory.          *)
(*                                                                           *)
(*        (c) Copyright, Capital Normal University, China, 2018.             *)
(*     Authors: Liming Li, Zhiping Shi, Yong Guan, Guohui Wang, Sha Ma.      *)
(* ========================================================================= *)

needs "Geometric_Algebra/geometricalgebra.ml";;
needs "Quaternions/make.ml";;

(* ------------------------------------------------------------------------- *)
(* Complexes in GA.                                                          *)
(* ------------------------------------------------------------------------- *)

let DIMINDEX_GA010 = Miz3_inline.prove
 (`dimindex(:('0,'1,'0)geomalg) = dimindex(:2)`,
  ("@binding:Geometric_Algebra/quaternions.ml:15:4:DIMINDEX_GA010:0", {miz|dimindex (:('0,'1,'0)geomalg) = dimindex (:2) by (REWRITE_TAC [DIMINDEX_2; DIMINDEX_GEOMALG; PDIMINDEX_0; PDIMINDEX_1] THEN ARITH_TAC);
|miz}));;

let COMPLEX_PRODUCT_GA010 = Miz3_inline.prove
 (`!x y:real^('0,'1,'0)geomalg.
     x * y =
       (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
       (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1}`,
  ("@binding:Geometric_Algebra/quaternions.ml:19:4:COMPLEX_PRODUCT_GA010:0", {miz|!(x:real^('0,'1,'0)geomalg) y. (x * y =
(x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
(x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1})
proof
  let x y be real^('0,'1,'0)geomalg;
  (x $$ {} % (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {} +
   x $$ {1} % (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {1}) *
  (y $$ {} % (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {} +
   y $$ {1} % (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {1}) =
  (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) %
  (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {} +
  (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) %
  (mbasis :(num->bool)->real^('0,'1,'0)geomalg) {1} [sufficient5] by CONV_TAC GEOM_ARITH;
  (vsum :((num->bool)->bool)->((num->bool)->real^('0,'1,'0)geomalg)->real^('0,'1,'0)geomalg)
  {{}, {1}}
  (\s. x $$ s % mbasis s) *
  (vsum :((num->bool)->bool)->((num->bool)->real^('0,'1,'0)geomalg)->real^('0,'1,'0)geomalg)
  {{}, {1}}
  (\s. y $$ s % mbasis s) =
  (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
  (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1} [sufficient4] by SIMP_TAC
    [VSUM_CLAUSES;
    FINITE_INSERT;
    FINITE_SING;
    IN_INSERT;
    IN_SING;
    NOT_EMPTY_INSERT;
    VSUM_SING], sufficient5;
  vsum {s | s SUBSET {1}}
  (\s. x $$ s % (mbasis s :real^('0,'1,'0)geomalg)) *
  vsum {s | s SUBSET {1}}
  (\s. y $$ s % (mbasis s :real^('0,'1,'0)geomalg)) =
  (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
  (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1} [sufficient3] by REWRITE_TAC
    [prove
       (`{s | s SUBSET {1}} = {{}, {1}}`,
         (then_ (REWRITE_TAC [POWERSET_CLAUSES]) (SET_TAC [])))], sufficient4;
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'1) + pdimindex (:'0)}
  (\s. x $$ s % (mbasis s :real^('0,'1,'0)geomalg)) *
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'1) + pdimindex (:'0)}
  (\s. y $$ s % (mbasis s :real^('0,'1,'0)geomalg)) =
  (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
  (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1} [sufficient2] by REWRITE_TAC [PDIMINDEX_0; PDIMINDEX_1; ADD_0; ADD_SYM; NUMSEG_SING], sufficient3;
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'1) + pdimindex (:'0)}
  (\s. x $$ s % mbasis s) *
  y =
  (x $$ {} * y $$ {} - x $$ {1} * y $$ {1}) % mbasis {} +
  (x $$ {} * y $$ {1} + x $$ {1} * y $$ {}) % mbasis {1} [sufficient] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) ONCE_DEPTH_CONV)
    [GSYM MVBASIS_EXPANSION], sufficient2;
qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) ONCE_DEPTH_CONV)
  [GSYM MVBASIS_EXPANSION], sufficient;
|miz}));;

(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:31:0:__miz3_expression_31_0:0" {miz|(mbasis :(num->bool)->real^('0,'1,'0)geomalg) {1} *
(mbasis :(num->bool)->real^('0,'1,'0)geomalg) {1} =
--(mbasis :(num->bool)->real^('0,'1,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:32:0:__miz3_expression_32_0:0" {miz|(mbasis :(num->bool)->real^('2,'0,'0)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('2,'0,'0)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('2,'0,'0)geomalg) {} by GEOM_ARITH;
|miz});;

(* ------------------------------------------------------------------------- *)
(* Quaternions in GA.                                                        *)
(* ------------------------------------------------------------------------- *)

let DIMINDEX_GA020 = Miz3_inline.prove
 (`dimindex(:('0,'2,'0)geomalg) = dimindex(:4)`,
  ("@binding:Geometric_Algebra/quaternions.ml:38:4:DIMINDEX_GA020:0", {miz|dimindex (:('0,'2,'0)geomalg) = dimindex (:4) by (REWRITE_TAC [DIMINDEX_4; DIMINDEX_GEOMALG; PDIMINDEX_0; PDIMINDEX_2] THEN ARITH_TAC);
|miz}));;

let QUAT_PRODUCT_GA020 = Miz3_inline.prove
 (`!x y:real^('0,'2,'0)geomalg.
     x * y =
       (x $$ {} * y $$ {} - x $$ {1} * y $$ {1} - x $$ {2} * y $$ {2} - x $$ {1,2} * y $$ {1,2}) % mbasis {} +
       (x $$ {} * y $$ {1} + x $$ {1} * y $$ {} + x $$ {2} * y $$ {1,2} - x $$ {1,2} * y $$ {2}) % mbasis {1} +
       (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1,2} + x $$ {2} * y $$ {} + x $$ {1,2} * y $$ {1}) % mbasis {2} +
       (x $$ {} * y $$ {1,2} + x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} + x $$ {1,2} * y $$ {}) % mbasis {1,2}`,
  ("@binding:Geometric_Algebra/quaternions.ml:42:4:QUAT_PRODUCT_GA020:0", {miz|!(x:real^('0,'2,'0)geomalg) y. (x * y =
(x $$ {} * y $$ {} -
 x $$ {1} * y $$ {1} -
 x $$ {2} * y $$ {2} -
 x $$ {1, 2} * y $$ {1, 2}) %
mbasis {} +
(x $$ {} * y $$ {1} +
 x $$ {1} * y $$ {} +
 x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
mbasis {1} +
(x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
 x $$ {2} * y $$ {} +
 x $$ {1, 2} * y $$ {1}) %
mbasis {2} +
(x $$ {} * y $$ {1, 2} +
 x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
 x $$ {1, 2} * y $$ {}) %
mbasis {1, 2})
proof
  let x y be real^('0,'2,'0)geomalg;
  (x $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   x $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
   x $$ {2} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
   x $$ {1, 2} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}) *
  (y $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   y $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
   y $$ {2} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
   y $$ {1, 2} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} [sufficient10] by CONV_TAC GEOM_ARITH;
  (x $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   (if (forall x. x = 1 <=> x = 2) \/
       (forall x. x = 1 <=> x = 1 \/ x = 2)
    then if forall x. x = 2 <=> x = 1 \/ x = 2
         then x $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
         else x $$ {2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
              x $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
    else x $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
         (if forall x. x = 2 <=> x = 1 \/ x = 2
          then x $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
          else x $$ {2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
               x $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}))) *
  (y $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   (if (forall x. x = 1 <=> x = 2) \/
       (forall x. x = 1 <=> x = 1 \/ x = 2)
    then if forall x. x = 2 <=> x = 1 \/ x = 2
         then y $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
         else y $$ {2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
              y $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
    else y $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
         (if forall x. x = 2 <=> x = 1 \/ x = 2
          then y $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
          else y $$ {2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
               y $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}))) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} [sufficient9] by REWRITE_TAC
    [prove
       (`!a b:num. (!x. (x=a) <=> (x=b)) <=> (a=b)`,
         (MESON_TAC []));
    prove
      (`!a b:num. (!x. (x=a) <=> (x=a) \/ (x=b)) <=> (a=b)`,
        (MESON_TAC []));
    DISJ_SYM;
    ARITH_EQ], sufficient10;
  (x $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   (if {1} = {2} \/ {1} = {1, 2}
    then if {2} = {1, 2}
         then x $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
         else x $$ {2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
              x $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
    else x $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
         (if {2} = {1, 2}
          then x $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
          else x $$ {2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
               x $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}))) *
  (y $$ {} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
   (if {1} = {2} \/ {1} = {1, 2}
    then if {2} = {1, 2}
         then y $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
         else y $$ {2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
              y $$ {1, 2} %
              (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
    else y $$ {1} % (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
         (if {2} = {1, 2}
          then y $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}
          else y $$ {2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
               y $$ {1, 2} %
               (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}))) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} [sufficient8] by SIMP_TAC [EXTENSION; IN_INSERT; NOT_IN_EMPTY], sufficient9;
  (vsum :((num->bool)->bool)->((num->bool)->real^('0,'2,'0)geomalg)->real^('0,'2,'0)geomalg)
  {{}, {1}, {2}, {1, 2}}
  (\s. x $$ s % mbasis s) *
  (vsum :((num->bool)->bool)->((num->bool)->real^('0,'2,'0)geomalg)->real^('0,'2,'0)geomalg)
  {{}, {1}, {2}, {1, 2}}
  (\s. y $$ s % mbasis s) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient7] by SIMP_TAC
    [VSUM_CLAUSES;
    FINITE_INSERT;
    FINITE_SING;
    IN_INSERT;
    IN_SING;
    NOT_EMPTY_INSERT;
    VSUM_SING], sufficient8;
  vsum {s | s SUBSET {2, 1}}
  (\s. x $$ s % (mbasis s :real^('0,'2,'0)geomalg)) *
  vsum {s | s SUBSET {2, 1}}
  (\s. y $$ s % (mbasis s :real^('0,'2,'0)geomalg)) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient6] by REWRITE_TAC
    [prove
       (`{s | s SUBSET {2,1}} = {{}, {1}, {2}, {1,2}}`,
         (then_
            (then_
               (then_
                  (thenl_
                     (then_
                        (then_
                           (thenl_
                              (then_
                                 (thenl_
                                    (then_
                                       (then_
                                          (then_
                                             (thenl_
                                                (then_
                                                   (then_
                                                      (then_
                                                         (then_
                                                            (then_
                                                               (then_
                                                                  (REWRITE_TAC
                                                                     [POWERSET_CLAUSES])
                                                                  (REWRITE_TAC
                                                                     [EXTENSION]))
                                                               GEN_TAC)
                                                            (REWRITE_TAC
                                                               [IN_UNION;
                                                               IN_IMAGE;
                                                               IN_INSERT;
                                                               NOT_IN_EMPTY]))
                                                         (REWRITE_TAC
                                                            [GSYM DISJ_ASSOC]))
                                                      (MATCH_MP_TAC
                                                         (TAUT
                                                            `p1 = q1 /\ p2 = q2 ==> (p1 \/ p2) = (q1 \/q2)`)))
                                                   CONJ_TAC)
                                                [SET_TAC []; ALL_TAC])
                                             (MATCH_MP_TAC
                                                (TAUT
                                                   `p1 = q1 /\ p2 = q2 ==> (p1 \/ p2) = (q1 \/q2)`)))
                                          CONJ_TAC) EQ_TAC)
                                    [SET_TAC []; ALL_TAC; SET_TAC []; ALL_TAC])
                                 STRIP_TAC)
                              [EXISTS_TAC `{}:num->bool`;
                              EXISTS_TAC `{}:num->bool`;
                              EXISTS_TAC `{1}:num->bool`])
                           (ASM_REWRITE_TAC [])) CONJ_TAC)
                     [SET_TAC []; ALL_TAC]) DISJ2_TAC)
               (EXISTS_TAC `{}:num->bool`)) (ASM_REWRITE_TAC [])))], sufficient7;
  vsum {s | s SUBSET (if 1 <= SUC 1 then SUC 1 INSERT (1..1) else 1..1)}
  (\s. x $$ s % (mbasis s :real^('0,'2,'0)geomalg)) *
  vsum {s | s SUBSET (if 1 <= SUC 1 then SUC 1 INSERT (1..1) else 1..1)}
  (\s. y $$ s % (mbasis s :real^('0,'2,'0)geomalg)) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient5] by REWRITE_TAC [ARITH; NUMSEG_SING], sufficient6;
  vsum {s | s SUBSET 1..SUC 1}
  (\s. x $$ s % (mbasis s :real^('0,'2,'0)geomalg)) *
  vsum {s | s SUBSET 1..SUC 1}
  (\s. y $$ s % (mbasis s :real^('0,'2,'0)geomalg)) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient4] by REWRITE_TAC [NUMSEG_CLAUSES], sufficient5;
  vsum {s | s SUBSET 1..2}
  (\s. x $$ s % (mbasis s :real^('0,'2,'0)geomalg)) *
  vsum {s | s SUBSET 1..2}
  (\s. y $$ s % (mbasis s :real^('0,'2,'0)geomalg)) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient3] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [TWO], sufficient4;
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'2) + pdimindex (:'0)}
  (\s. x $$ s % (mbasis s :real^('0,'2,'0)geomalg)) *
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'2) + pdimindex (:'0)}
  (\s. y $$ s % (mbasis s :real^('0,'2,'0)geomalg)) =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient2] by REWRITE_TAC [PDIMINDEX_0; PDIMINDEX_2; ADD_0; ADD_SYM], sufficient3;
  vsum
  {s | s SUBSET 1..pdimindex (:'0) + pdimindex (:'2) + pdimindex (:'0)}
  (\s. x $$ s % mbasis s) *
  y =
  (x $$ {} * y $$ {} -
   x $$ {1} * y $$ {1} -
   x $$ {2} * y $$ {2} -
   x $$ {1, 2} * y $$ {1, 2}) %
  mbasis {} +
  (x $$ {} * y $$ {1} +
   x $$ {1} * y $$ {} +
   x $$ {2} * y $$ {1, 2} - x $$ {1, 2} * y $$ {2}) %
  mbasis {1} +
  (x $$ {} * y $$ {2} - x $$ {1} * y $$ {1, 2} +
   x $$ {2} * y $$ {} +
   x $$ {1, 2} * y $$ {1}) %
  mbasis {2} +
  (x $$ {} * y $$ {1, 2} +
   x $$ {1} * y $$ {2} - x $$ {2} * y $$ {1} +
   x $$ {1, 2} * y $$ {}) %
  mbasis {1, 2} [sufficient] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) ONCE_DEPTH_CONV)
    [GSYM MVBASIS_EXPANSION], sufficient2;
qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) ONCE_DEPTH_CONV)
  [GSYM MVBASIS_EXPANSION], sufficient;
|miz}));;

(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:68:0:__miz3_expression_68_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} =
--(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:69:0:__miz3_expression_69_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} =
--(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:70:0:__miz3_expression_70_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:71:0:__miz3_expression_71_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} =
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:72:0:__miz3_expression_72_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} =
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:73:0:__miz3_expression_73_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} =
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:74:0:__miz3_expression_74_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} =
--((mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} *
   (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:75:0:__miz3_expression_75_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} =
--((mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} *
   (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:76:0:__miz3_expression_76_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} =
--((mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} *
   (mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:77:0:__miz3_expression_77_0:0" {miz|(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {2} *
(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('0,'2,'0)geomalg) {} by GEOM_ARITH;
|miz});;

let geomalg_300_quat = new_definition
`geomalg_300_quat (q:quat) =
  (Re q) % mbasis{} +
  (Im1 q) % mbasis{2,3} +
  (Im2 q) % mbasis{1,2} +
  (Im3 q) % (--(mbasis{1,3}:real^('3,'0,'0)geomalg))`;;

let CNJ_QUAT = Miz3_inline.prove
(`!q:quat. conjugation (geomalg_300_quat q) = geomalg_300_quat (cnj q)`,
  ("@binding:Geometric_Algebra/quaternions.ml:86:4:CNJ_QUAT:0", {miz|!q. conjugation (geomalg_300_quat q) = geomalg_300_quat (quat_cnj q) [1]
proof
  let q be real^4;
  !s.
      s SUBSET 1..pdimindex (:'3) + pdimindex (:'0) + pdimindex (:'0)
      ==> real_mul
          (real_pow (real_neg (real_of_num 1))
          ((CARD s * (CARD s - 1)) DIV 2 +
           CARD
           (s INTER
            (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
          (setindex
           (vector_add
            (quat_Re q % (mvbasis {} :real^('3,'0,'0)geomalg))
           (vector_add (Im1 q % mvbasis {2, 3})
           (vector_add (Im2 q % mvbasis {1, 2})
           (Im3 q % vector_neg (mvbasis {1, 3})))))
          s) =
          setindex
          (vector_add
           (quat_Re q % (mvbasis {} :real^('3,'0,'0)geomalg))
          (vector_add (real_neg (Im1 q) % mvbasis {2, 3})
          (vector_add (real_neg (Im2 q) % mvbasis {1, 2})
          (real_neg (Im3 q) % vector_neg (mvbasis {1, 3})))))
          s [2]
  proof
    let s be num->bool;
    assume s SUBSET
           1..pdimindex (:'3) + pdimindex (:'0) + pdimindex (:'0) [3];
    s = {}
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (quat_Re q) (real_of_num 1)) =
    real_mul (quat_Re q) (real_of_num 1) [4]
    proof
      assume s = {} [5];
      real_mul (real_of_num 1) (real_mul (quat_Re q) (real_of_num 1)) =
      real_mul (quat_Re q) (real_of_num 1) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,5;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) {} *
        ((CARD :(num->bool)->num) {} - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (quat_Re q) (real_of_num 1)) =
      real_mul (quat_Re q) (real_of_num 1) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,5,6;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) {} *
        ((CARD :(num->bool)->num) {} - 1)) DIV
       2 +
       (CARD :(num->bool)->num) ({} INTER (3 + 1..3 + 0))))
      (real_mul (quat_Re q) (real_of_num 1)) =
      real_mul (quat_Re q) (real_of_num 1) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,5,8;
    ~(s = {})
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (quat_Re q) (real_of_num 0)) =
    real_mul (quat_Re q) (real_of_num 0) [9]
    proof
      assume ~(s = {}) [10];
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + 0))
      (real_mul (quat_Re q) (real_of_num 0)) =
      real_mul (quat_Re q) (real_of_num 0) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,10;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) s * ((CARD :(num->bool)->num) s - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (quat_Re q) (real_of_num 0)) =
      real_mul (quat_Re q) (real_of_num 0) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,10,11;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + CARD (s INTER (3 + 1..3 + 0))))
      (real_mul (quat_Re q) (real_of_num 0)) =
      real_mul (quat_Re q) (real_of_num 0) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,10,13;
    real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0))) =
    real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,9;
    s = {2, 3}
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im1 q) (real_of_num 1)) =
    real_mul (real_neg (Im1 q)) (real_of_num 1) [15]
    proof
      assume s = {2, 3} [16];
      real_mul (real_neg (real_of_num 1))
      (real_mul (Im1 q) (real_of_num 1)) =
      real_mul (real_neg (Im1 q)) (real_of_num 1) [17]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,16;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) {2, 3} *
        ((CARD :(num->bool)->num) {2, 3} - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im1 q) (real_of_num 1)) =
      real_mul (real_neg (Im1 q)) (real_of_num 1) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,16,17;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD {2, 3} * (CARD {2, 3} - 1)) DIV 2 +
       CARD ({2, 3} INTER (3 + 1..3 + 0))))
      (real_mul (Im1 q) (real_of_num 1)) =
      real_mul (real_neg (Im1 q)) (real_of_num 1) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,16,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,16,19;
    ~(s = {2, 3})
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im1 q) (real_of_num 0)) =
    real_mul (real_neg (Im1 q)) (real_of_num 0) [20]
    proof
      assume ~(s = {2, 3}) [21];
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + 0))
      (real_mul (Im1 q) (real_of_num 0)) =
      real_mul (real_neg (Im1 q)) (real_of_num 0) [22]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,21;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) s * ((CARD :(num->bool)->num) s - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im1 q) (real_of_num 0)) =
      real_mul (real_neg (Im1 q)) (real_of_num 0) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,21,22;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + CARD (s INTER (3 + 1..3 + 0))))
      (real_mul (Im1 q) (real_of_num 0)) =
      real_mul (real_neg (Im1 q)) (real_of_num 0) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,21,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,21,24;
    real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im1 q) (if s = {2, 3} then (real_of_num 1) else (real_of_num 0))) =
    real_mul (real_neg (Im1 q))
    (if s = {2, 3} then (real_of_num 1) else (real_of_num 0)) [25]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,15,20;
    s = {1, 2}
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (real_of_num 1)) =
    real_mul (real_neg (Im2 q)) (real_of_num 1) [26]
    proof
      assume s = {1, 2} [27];
      real_mul (real_neg (real_of_num 1))
      (real_mul (Im2 q) (real_of_num 1)) =
      real_mul (real_neg (Im2 q)) (real_of_num 1) [28]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,27;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) {1, 2} *
        ((CARD :(num->bool)->num) {1, 2} - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im2 q) (real_of_num 1)) =
      real_mul (real_neg (Im2 q)) (real_of_num 1) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,27,28;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD {1, 2} * (CARD {1, 2} - 1)) DIV 2 +
       CARD ({1, 2} INTER (3 + 1..3 + 0))))
      (real_mul (Im2 q) (real_of_num 1)) =
      real_mul (real_neg (Im2 q)) (real_of_num 1) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,27,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,27,30;
    ~(s = {1, 2})
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (real_of_num 0)) =
    real_mul (real_neg (Im2 q)) (real_of_num 0) [31]
    proof
      assume ~(s = {1, 2}) [32];
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + 0))
      (real_mul (Im2 q) (real_of_num 0)) =
      real_mul (real_neg (Im2 q)) (real_of_num 0) [33]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,32;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) s * ((CARD :(num->bool)->num) s - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im2 q) (real_of_num 0)) =
      real_mul (real_neg (Im2 q)) (real_of_num 0) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,32,33;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + CARD (s INTER (3 + 1..3 + 0))))
      (real_mul (Im2 q) (real_of_num 0)) =
      real_mul (real_neg (Im2 q)) (real_of_num 0) [35]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,32,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,32,35;
    real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (if s = {1, 2} then (real_of_num 1) else (real_of_num 0))) =
    real_mul (real_neg (Im2 q))
    (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)) [36]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,26,31;
    s = {1, 3}
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q) (real_mul (real_neg (real_of_num 1)) (real_of_num 1))) =
    real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1)) (real_of_num 1)) [37]
    proof
      assume s = {1, 3} [38];
      real_mul (real_neg (real_of_num 1))
      (real_mul (Im3 q) (real_neg (real_of_num 1))) =
      real_mul (real_neg (Im3 q)) (real_neg (real_of_num 1)) [39]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,38;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) {1, 3} *
        ((CARD :(num->bool)->num) {1, 3} - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im3 q)
      (real_mul (real_neg (real_of_num 1)) (real_of_num 1))) =
      real_mul (real_neg (Im3 q))
      (real_mul (real_neg (real_of_num 1)) (real_of_num 1)) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,38,39;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD {1, 3} * (CARD {1, 3} - 1)) DIV 2 +
       CARD ({1, 3} INTER (3 + 1..3 + 0))))
      (real_mul (Im3 q)
      (real_mul (real_neg (real_of_num 1)) (real_of_num 1))) =
      real_mul (real_neg (Im3 q))
      (real_mul (real_neg (real_of_num 1)) (real_of_num 1)) [41]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,38,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,38,41;
    ~(s = {1, 3})
    ==> real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q) (real_mul (real_neg (real_of_num 1)) (real_of_num 0))) =
    real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1)) (real_of_num 0)) [42]
    proof
      assume ~(s = {1, 3}) [43];
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + 0))
      (real_mul (Im3 q) (real_of_num 0)) =
      real_mul (real_neg (Im3 q)) (real_of_num 0) [44]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,43;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      (((CARD :(num->bool)->num) s * ((CARD :(num->bool)->num) s - 1)) DIV
       2 +
       (CARD :(num->bool)->num) {}))
      (real_mul (Im3 q)
      (real_mul (real_neg (real_of_num 1)) (real_of_num 0))) =
      real_mul (real_neg (Im3 q))
      (real_mul (real_neg (real_of_num 1)) (real_of_num 0)) [45]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REVERSION_CONV),3,43,44;
      real_mul
      (real_pow (real_neg (real_of_num 1))
      ((CARD s * (CARD s - 1)) DIV 2 + CARD (s INTER (3 + 1..3 + 0))))
      (real_mul (Im3 q)
      (real_mul (real_neg (real_of_num 1)) (real_of_num 0))) =
      real_mul (real_neg (Im3 q))
      (real_mul (real_neg (real_of_num 1)) (real_of_num 0)) [46]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; NUMSEG_CONV (parse_term "4..3"); INTER_EMPTY]),3,43,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PDIMINDEX_3; PDIMINDEX_0]),3,43,46;
    real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q)
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0)))) =
    real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0))) [47]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,37,42;
    real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (if s = {1, 2} then (real_of_num 1) else (real_of_num 0))))
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q)
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0))))) =
    real_add
    (real_mul (real_neg (Im2 q))
    (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)))
    (real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0)))) [48]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),3,36,47;
    real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im1 q) (if s = {2, 3} then (real_of_num 1) else (real_of_num 0))))
    (real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (if s = {1, 2} then (real_of_num 1) else (real_of_num 0))))
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q)
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0)))))) =
    real_add
    (real_mul (real_neg (Im1 q))
    (if s = {2, 3} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (real_neg (Im2 q))
    (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)))
    (real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0))))) [49]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),3,25,48;
    real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0))))
    (real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im1 q) (if s = {2, 3} then (real_of_num 1) else (real_of_num 0))))
    (real_add
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im2 q) (if s = {1, 2} then (real_of_num 1) else (real_of_num 0))))
    (real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_mul (Im3 q)
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0))))))) =
    real_add
    (real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (real_neg (Im1 q))
    (if s = {2, 3} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (real_neg (Im2 q))
    (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)))
    (real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0)))))) [50]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),3,14,49;
    real_mul
    (real_pow (real_neg (real_of_num 1))
    ((CARD s * (CARD s - 1)) DIV 2 +
    CARD (s INTER (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
    (real_add
    (real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (Im1 q) (if s = {2, 3} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (Im2 q) (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)))
    (real_mul (Im3 q)
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0))))))) =
    real_add
    (real_mul (quat_Re q) (if s = {} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (real_neg (Im1 q))
    (if s = {2, 3} then (real_of_num 1) else (real_of_num 0)))
    (real_add
    (real_mul (real_neg (Im2 q))
    (if s = {1, 2} then (real_of_num 1) else (real_of_num 0)))
    (real_mul (real_neg (Im3 q))
    (real_mul (real_neg (real_of_num 1))
    (if s = {1, 3} then (real_of_num 1) else (real_of_num 0)))))) [51]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB]),3,50;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [VECTOR_NEG_MINUS1;
  GEOMALG_ADD_COMPONENT;
  GEOMALG_MUL_COMPONENT;
  MVBASIS_COMPONENT]),3,51;
  lambdaset
  (\s.
       real_mul
       (real_pow (real_neg (real_of_num 1))
       ((CARD s * (CARD s - 1)) DIV 2 +
        CARD
        (s INTER
         (pdimindex (:'3) + 1..pdimindex (:'3) + pdimindex (:'0)))))
       (setindex
        (vector_add (quat_Re q % (mvbasis {} :real^('3,'0,'0)geomalg))
        (vector_add (Im1 q % mvbasis {2, 3})
        (vector_add (Im2 q % mvbasis {1, 2})
        (Im3 q % vector_neg (mvbasis {1, 3})))))
       s)) =
  vector_add (quat_Re q % (mvbasis {} :real^('3,'0,'0)geomalg))
  (vector_add (real_neg (Im1 q) % mvbasis {2, 3})
  (vector_add (real_neg (Im2 q) % mvbasis {1, 2})
  (real_neg (Im3 q) % vector_neg (mvbasis {1, 3})))) [52]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GEOMALG_BETA; GEOMALG_EQ]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [conjugation; geomalg_300_quat; quat_cnj; QUAT_COMPONENTS]),52;
|miz}));;

(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:110:0:__miz3_expression_110_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} =
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:111:0:__miz3_expression_111_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:112:0:__miz3_expression_112_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} *
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} =
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:113:0:__miz3_expression_113_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:114:0:__miz3_expression_114_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} =
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:115:0:__miz3_expression_115_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} =
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:116:0:__miz3_expression_116_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} =
--((mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} *
   (mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:117:0:__miz3_expression_117_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} =
--(--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} *
   (mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:118:0:__miz3_expression_118_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} =
--((mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} *
   --(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:119:0:__miz3_expression_119_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {1, 3} =
--(mbasis :(num->bool)->real^('3,'0,'0)geomalg) {} by GEOM_ARITH;
|miz});;

(* ------------------------------------------------------------------------- *)
(* Dual quaternions in GA.                                                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:125:0:__miz3_expression_125_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} =
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:126:0:__miz3_expression_126_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:127:0:__miz3_expression_127_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} *
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} =
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:128:0:__miz3_expression_128_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} =
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:129:0:__miz3_expression_129_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} =
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:130:0:__miz3_expression_130_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} =
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:131:0:__miz3_expression_131_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} =
--((mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
   (mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:132:0:__miz3_expression_132_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} =
--(--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} *
   (mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:133:0:__miz3_expression_133_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} =
--((mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
   --(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3}) by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:134:0:__miz3_expression_134_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} =
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:135:0:__miz3_expression_135_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} =
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {2, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:136:0:__miz3_expression_136_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} =
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:137:0:__miz3_expression_137_0:0" {miz|--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} =
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} *
--(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 3} by GEOM_ARITH;
|miz});;
(Miz3_inline.theorem "@binding:Geometric_Algebra/quaternions.ml:138:0:__miz3_expression_138_0:0" {miz|(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} *
(mbasis :(num->bool)->real^('3,'0,'1)geomalg) {1, 2, 3, 4} =
vec 0 by GEOM_ARITH;
|miz});;

(* ========================================================================= *)
(* Abstract version of symbolic trajectory evaluation.                       *)
(*                                                                           *)
(* Based on the paper "Symbolic Trajectory Evaluation in a Nutshell"         *)
(* by Tom Melham & Ashish Darbari, 2002 (still unpublished?)                 *)
(* ========================================================================= *)

parse_as_infix("&&",(16,"right"));;
parse_as_infix("<<=",(14,"right"));;
parse_as_infix(">->",(13,"right"));;
parse_as_infix(">~~>",(6,"right"));;

(* ------------------------------------------------------------------------- *)
(* Some type of nodes that we don't really care much about.                  *)
(* ------------------------------------------------------------------------- *)

let node_INDUCT,node_RECURSION = define_type
  "node = Node num";;

(* ------------------------------------------------------------------------- *)
(* Also "abstract" propositional formulas (i.e. we never unfold "eval").     *)
(* ------------------------------------------------------------------------- *)

let propform_INDUCT,propform_RECURSION = define_type
  "propform = Propform (num->bool)->bool";;

let eval = new_recursive_definition propform_RECURSION
  `eval (Propform p) v = p v`;;

(* ------------------------------------------------------------------------- *)
(* Quaternary lattice.                                                       *)
(* ------------------------------------------------------------------------- *)

let quat_INDUCT,quat_RECURSION = define_type
 "quat = X | ZERO | ONE | TOP";;

let quat_DISTINCT = (Miz3_inline.theorem "@binding:Examples/ste.ml:37:4:quat_DISTINCT:0" {miz|~((X:quat) = (ZERO:quat)) /\
~((X:quat) = (ONE:quat)) /\
~((X:quat) = (TOP:quat)) /\
~((ZERO:quat) = (ONE:quat)) /\
~((ZERO:quat) = (TOP:quat)) /\
~((ONE:quat) = (TOP:quat)) [1] by ACCEPT_TAC (prove_constructors_distinct quat_RECURSION);
|miz});;

(* ------------------------------------------------------------------------- *)
(* Basic lattice operations.                                                 *)
(* ------------------------------------------------------------------------- *)

let qle = new_definition
  `x <<= y <=> x = X \/ y = TOP \/ x = y`;;

let qjoin = new_definition
  `x && y = if x <<= y then y else if y <<= x then x else TOP`;;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas about the quaternary lattice.                              *)
(* ------------------------------------------------------------------------- *)

let QLE_REFL = Miz3_inline.prove
 (`!x. x <<= x`,
  ("@binding:Examples/ste.ml:53:4:QLE_REFL:0", {miz|!(x:quat). (x:quat) <<= (x:quat) [1] by REWRITE_TAC [qle];
|miz}));;

let QLE_TRANS = Miz3_inline.prove
 (`!x y z. x <<= y /\ y <<= z ==> x <<= z`,
  ("@binding:Examples/ste.ml:57:4:QLE_TRANS:0", {miz|!(x:quat) (y:quat) (z:quat).
    (x:quat) <<= (y:quat) /\ (y:quat) <<= (z:quat)
    ==> (x:quat) <<= (z:quat) [1]
proof
  (X:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)
  ==> (X:quat) <<= (X:quat) [2] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) /\ (X:quat) <<= (ZERO:quat)
  ==> (X:quat) <<= (ZERO:quat) [3] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) /\ (X:quat) <<= (ONE:quat)
  ==> (X:quat) <<= (ONE:quat) [4] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) /\ (X:quat) <<= (TOP:quat)
  ==> (X:quat) <<= (TOP:quat) [5] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (X:quat)
  ==> (X:quat) <<= (X:quat) [6] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)
  ==> (X:quat) <<= (ZERO:quat) [7] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ONE:quat)
  ==> (X:quat) <<= (ONE:quat) [8] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (TOP:quat)
  ==> (X:quat) <<= (TOP:quat) [9] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (X:quat)
  ==> (X:quat) <<= (X:quat) [10] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ZERO:quat)
  ==> (X:quat) <<= (ZERO:quat) [11] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)
  ==> (X:quat) <<= (ONE:quat) [12] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (TOP:quat)
  ==> (X:quat) <<= (TOP:quat) [13] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (X:quat)
  ==> (X:quat) <<= (X:quat) [14] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ZERO:quat)
  ==> (X:quat) <<= (ZERO:quat) [15] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ONE:quat)
  ==> (X:quat) <<= (ONE:quat) [16] by REWRITE_TAC [qle; quat_DISTINCT];
  (X:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)
  ==> (X:quat) <<= (TOP:quat) [17] by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)
  ==> (ZERO:quat) <<= (X:quat) [18] by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (X:quat) /\ (X:quat) <<= (ZERO:quat)
  ==> (ZERO:quat) <<= (ZERO:quat) [19]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (X:quat) /\ (X:quat) <<= (ONE:quat)
  ==> (ZERO:quat) <<= (ONE:quat) [20]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (X:quat) /\ (X:quat) <<= (TOP:quat)
  ==> (ZERO:quat) <<= (TOP:quat) [21]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (X:quat)
  ==> (ZERO:quat) <<= (X:quat) [22] by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)
  ==> (ZERO:quat) <<= (ZERO:quat) [23]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ONE:quat)
  ==> (ZERO:quat) <<= (ONE:quat) [24]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (TOP:quat)
  ==> (ZERO:quat) <<= (TOP:quat) [25]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (X:quat)
  ==> (ZERO:quat) <<= (X:quat) [26] by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ZERO:quat)
  ==> (ZERO:quat) <<= (ZERO:quat) [27]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)
  ==> (ZERO:quat) <<= (ONE:quat) [28]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (TOP:quat)
  ==> (ZERO:quat) <<= (TOP:quat) [29]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (X:quat)
  ==> (ZERO:quat) <<= (X:quat) [30] by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ZERO:quat)
  ==> (ZERO:quat) <<= (ZERO:quat) [31]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ONE:quat)
  ==> (ZERO:quat) <<= (ONE:quat) [32]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ZERO:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)
  ==> (ZERO:quat) <<= (TOP:quat) [33]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)
  ==> (ONE:quat) <<= (X:quat) [34] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (X:quat) /\ (X:quat) <<= (ZERO:quat)
  ==> (ONE:quat) <<= (ZERO:quat) [35]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (X:quat) /\ (X:quat) <<= (ONE:quat)
  ==> (ONE:quat) <<= (ONE:quat) [36] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (X:quat) /\ (X:quat) <<= (TOP:quat)
  ==> (ONE:quat) <<= (TOP:quat) [37] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (X:quat)
  ==> (ONE:quat) <<= (X:quat) [38] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)
  ==> (ONE:quat) <<= (ZERO:quat) [39]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ONE:quat)
  ==> (ONE:quat) <<= (ONE:quat) [40] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (TOP:quat)
  ==> (ONE:quat) <<= (TOP:quat) [41] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (X:quat)
  ==> (ONE:quat) <<= (X:quat) [42] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ZERO:quat)
  ==> (ONE:quat) <<= (ZERO:quat) [43]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)
  ==> (ONE:quat) <<= (ONE:quat) [44] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (TOP:quat)
  ==> (ONE:quat) <<= (TOP:quat) [45] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (X:quat)
  ==> (ONE:quat) <<= (X:quat) [46] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ZERO:quat)
  ==> (ONE:quat) <<= (ZERO:quat) [47]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ONE:quat)
  ==> (ONE:quat) <<= (ONE:quat) [48] by REWRITE_TAC [qle; quat_DISTINCT];
  (ONE:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)
  ==> (ONE:quat) <<= (TOP:quat) [49] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)
  ==> (TOP:quat) <<= (X:quat) [50] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (X:quat) /\ (X:quat) <<= (ZERO:quat)
  ==> (TOP:quat) <<= (ZERO:quat) [51]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (X:quat) /\ (X:quat) <<= (ONE:quat)
  ==> (TOP:quat) <<= (ONE:quat) [52] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (X:quat) /\ (X:quat) <<= (TOP:quat)
  ==> (TOP:quat) <<= (TOP:quat) [53] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (X:quat)
  ==> (TOP:quat) <<= (X:quat) [54] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)
  ==> (TOP:quat) <<= (ZERO:quat) [55]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ONE:quat)
  ==> (TOP:quat) <<= (ONE:quat) [56] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (TOP:quat)
  ==> (TOP:quat) <<= (TOP:quat) [57] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (X:quat)
  ==> (TOP:quat) <<= (X:quat) [58] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ZERO:quat)
  ==> (TOP:quat) <<= (ZERO:quat) [59]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)
  ==> (TOP:quat) <<= (ONE:quat) [60] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (TOP:quat)
  ==> (TOP:quat) <<= (TOP:quat) [61] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (X:quat)
  ==> (TOP:quat) <<= (X:quat) [62] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ZERO:quat)
  ==> (TOP:quat) <<= (ZERO:quat) [63]
    by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (ONE:quat)
  ==> (TOP:quat) <<= (ONE:quat) [64] by REWRITE_TAC [qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)
  ==> (TOP:quat) <<= (TOP:quat) [65] by REWRITE_TAC [qle; quat_DISTINCT];
qed
  by MIZ3_HOL_BRANCHES [] 64 (REPEAT (then_ (MATCH_MP_TAC quat_INDUCT) (REPEAT CONJ_TAC))),2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65;
|miz}));;

let QLE_LJOIN = Miz3_inline.prove
 (`!x y z. x && y <<= z <=> x <<= z /\ y <<= z`,
  ("@binding:Examples/ste.ml:62:4:QLE_LJOIN:0", {miz|!(x:quat) (y:quat) (z:quat).
    (x:quat) && (y:quat) <<= (z:quat) =
    ((x:quat) <<= (z:quat) /\ (y:quat) <<= (z:quat)) [1]
proof
  (X:quat) && (X:quat) <<= (X:quat) =
  ((X:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)) [2]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (X:quat) <<= (ZERO:quat) =
  ((X:quat) <<= (ZERO:quat) /\ (X:quat) <<= (ZERO:quat)) [3]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (X:quat) <<= (ONE:quat) =
  ((X:quat) <<= (ONE:quat) /\ (X:quat) <<= (ONE:quat)) [4]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (X:quat) <<= (TOP:quat) =
  ((X:quat) <<= (TOP:quat) /\ (X:quat) <<= (TOP:quat)) [5]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ZERO:quat) <<= (X:quat) =
  ((X:quat) <<= (X:quat) /\ (ZERO:quat) <<= (X:quat)) [6]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ZERO:quat) <<= (ZERO:quat) =
  ((X:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)) [7]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ZERO:quat) <<= (ONE:quat) =
  ((X:quat) <<= (ONE:quat) /\ (ZERO:quat) <<= (ONE:quat)) [8]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ZERO:quat) <<= (TOP:quat) =
  ((X:quat) <<= (TOP:quat) /\ (ZERO:quat) <<= (TOP:quat)) [9]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ONE:quat) <<= (X:quat) =
  ((X:quat) <<= (X:quat) /\ (ONE:quat) <<= (X:quat)) [10]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ONE:quat) <<= (ZERO:quat) =
  ((X:quat) <<= (ZERO:quat) /\ (ONE:quat) <<= (ZERO:quat)) [11]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ONE:quat) <<= (ONE:quat) =
  ((X:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)) [12]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (ONE:quat) <<= (TOP:quat) =
  ((X:quat) <<= (TOP:quat) /\ (ONE:quat) <<= (TOP:quat)) [13]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (TOP:quat) <<= (X:quat) =
  ((X:quat) <<= (X:quat) /\ (TOP:quat) <<= (X:quat)) [14]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (TOP:quat) <<= (ZERO:quat) =
  ((X:quat) <<= (ZERO:quat) /\ (TOP:quat) <<= (ZERO:quat)) [15]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (TOP:quat) <<= (ONE:quat) =
  ((X:quat) <<= (ONE:quat) /\ (TOP:quat) <<= (ONE:quat)) [16]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) && (TOP:quat) <<= (TOP:quat) =
  ((X:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)) [17]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (X:quat) <<= (X:quat) =
  ((ZERO:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)) [18]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (X:quat) <<= (ZERO:quat) =
  ((ZERO:quat) <<= (ZERO:quat) /\ (X:quat) <<= (ZERO:quat)) [19]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (X:quat) <<= (ONE:quat) =
  ((ZERO:quat) <<= (ONE:quat) /\ (X:quat) <<= (ONE:quat)) [20]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (X:quat) <<= (TOP:quat) =
  ((ZERO:quat) <<= (TOP:quat) /\ (X:quat) <<= (TOP:quat)) [21]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ZERO:quat) <<= (X:quat) =
  ((ZERO:quat) <<= (X:quat) /\ (ZERO:quat) <<= (X:quat)) [22]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ZERO:quat) <<= (ZERO:quat) =
  ((ZERO:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)) [23]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ZERO:quat) <<= (ONE:quat) =
  ((ZERO:quat) <<= (ONE:quat) /\ (ZERO:quat) <<= (ONE:quat)) [24]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ZERO:quat) <<= (TOP:quat) =
  ((ZERO:quat) <<= (TOP:quat) /\ (ZERO:quat) <<= (TOP:quat)) [25]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ONE:quat) <<= (X:quat) =
  ((ZERO:quat) <<= (X:quat) /\ (ONE:quat) <<= (X:quat)) [26]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ONE:quat) <<= (ZERO:quat) =
  ((ZERO:quat) <<= (ZERO:quat) /\ (ONE:quat) <<= (ZERO:quat)) [27]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ONE:quat) <<= (ONE:quat) =
  ((ZERO:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)) [28]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (ONE:quat) <<= (TOP:quat) =
  ((ZERO:quat) <<= (TOP:quat) /\ (ONE:quat) <<= (TOP:quat)) [29]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (TOP:quat) <<= (X:quat) =
  ((ZERO:quat) <<= (X:quat) /\ (TOP:quat) <<= (X:quat)) [30]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (TOP:quat) <<= (ZERO:quat) =
  ((ZERO:quat) <<= (ZERO:quat) /\ (TOP:quat) <<= (ZERO:quat)) [31]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (TOP:quat) <<= (ONE:quat) =
  ((ZERO:quat) <<= (ONE:quat) /\ (TOP:quat) <<= (ONE:quat)) [32]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) && (TOP:quat) <<= (TOP:quat) =
  ((ZERO:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)) [33]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (X:quat) <<= (X:quat) =
  ((ONE:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)) [34]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (X:quat) <<= (ZERO:quat) =
  ((ONE:quat) <<= (ZERO:quat) /\ (X:quat) <<= (ZERO:quat)) [35]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (X:quat) <<= (ONE:quat) =
  ((ONE:quat) <<= (ONE:quat) /\ (X:quat) <<= (ONE:quat)) [36]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (X:quat) <<= (TOP:quat) =
  ((ONE:quat) <<= (TOP:quat) /\ (X:quat) <<= (TOP:quat)) [37]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ZERO:quat) <<= (X:quat) =
  ((ONE:quat) <<= (X:quat) /\ (ZERO:quat) <<= (X:quat)) [38]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ZERO:quat) <<= (ZERO:quat) =
  ((ONE:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)) [39]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ZERO:quat) <<= (ONE:quat) =
  ((ONE:quat) <<= (ONE:quat) /\ (ZERO:quat) <<= (ONE:quat)) [40]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ZERO:quat) <<= (TOP:quat) =
  ((ONE:quat) <<= (TOP:quat) /\ (ZERO:quat) <<= (TOP:quat)) [41]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ONE:quat) <<= (X:quat) =
  ((ONE:quat) <<= (X:quat) /\ (ONE:quat) <<= (X:quat)) [42]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ONE:quat) <<= (ZERO:quat) =
  ((ONE:quat) <<= (ZERO:quat) /\ (ONE:quat) <<= (ZERO:quat)) [43]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ONE:quat) <<= (ONE:quat) =
  ((ONE:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)) [44]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (ONE:quat) <<= (TOP:quat) =
  ((ONE:quat) <<= (TOP:quat) /\ (ONE:quat) <<= (TOP:quat)) [45]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (TOP:quat) <<= (X:quat) =
  ((ONE:quat) <<= (X:quat) /\ (TOP:quat) <<= (X:quat)) [46]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (TOP:quat) <<= (ZERO:quat) =
  ((ONE:quat) <<= (ZERO:quat) /\ (TOP:quat) <<= (ZERO:quat)) [47]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (TOP:quat) <<= (ONE:quat) =
  ((ONE:quat) <<= (ONE:quat) /\ (TOP:quat) <<= (ONE:quat)) [48]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) && (TOP:quat) <<= (TOP:quat) =
  ((ONE:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)) [49]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (X:quat) <<= (X:quat) =
  ((TOP:quat) <<= (X:quat) /\ (X:quat) <<= (X:quat)) [50]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (X:quat) <<= (ZERO:quat) =
  ((TOP:quat) <<= (ZERO:quat) /\ (X:quat) <<= (ZERO:quat)) [51]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (X:quat) <<= (ONE:quat) =
  ((TOP:quat) <<= (ONE:quat) /\ (X:quat) <<= (ONE:quat)) [52]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (X:quat) <<= (TOP:quat) =
  ((TOP:quat) <<= (TOP:quat) /\ (X:quat) <<= (TOP:quat)) [53]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ZERO:quat) <<= (X:quat) =
  ((TOP:quat) <<= (X:quat) /\ (ZERO:quat) <<= (X:quat)) [54]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ZERO:quat) <<= (ZERO:quat) =
  ((TOP:quat) <<= (ZERO:quat) /\ (ZERO:quat) <<= (ZERO:quat)) [55]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ZERO:quat) <<= (ONE:quat) =
  ((TOP:quat) <<= (ONE:quat) /\ (ZERO:quat) <<= (ONE:quat)) [56]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ZERO:quat) <<= (TOP:quat) =
  ((TOP:quat) <<= (TOP:quat) /\ (ZERO:quat) <<= (TOP:quat)) [57]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ONE:quat) <<= (X:quat) =
  ((TOP:quat) <<= (X:quat) /\ (ONE:quat) <<= (X:quat)) [58]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ONE:quat) <<= (ZERO:quat) =
  ((TOP:quat) <<= (ZERO:quat) /\ (ONE:quat) <<= (ZERO:quat)) [59]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ONE:quat) <<= (ONE:quat) =
  ((TOP:quat) <<= (ONE:quat) /\ (ONE:quat) <<= (ONE:quat)) [60]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (ONE:quat) <<= (TOP:quat) =
  ((TOP:quat) <<= (TOP:quat) /\ (ONE:quat) <<= (TOP:quat)) [61]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (TOP:quat) <<= (X:quat) =
  ((TOP:quat) <<= (X:quat) /\ (TOP:quat) <<= (X:quat)) [62]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (TOP:quat) <<= (ZERO:quat) =
  ((TOP:quat) <<= (ZERO:quat) /\ (TOP:quat) <<= (ZERO:quat)) [63]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (TOP:quat) <<= (ONE:quat) =
  ((TOP:quat) <<= (ONE:quat) /\ (TOP:quat) <<= (ONE:quat)) [64]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) && (TOP:quat) <<= (TOP:quat) =
  ((TOP:quat) <<= (TOP:quat) /\ (TOP:quat) <<= (TOP:quat)) [65]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
qed
  by MIZ3_HOL_BRANCHES [] 64 (REPEAT (then_ (MATCH_MP_TAC quat_INDUCT) (REPEAT CONJ_TAC))),2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65;
|miz}));;

let QLE_RJOIN = Miz3_inline.prove
 (`!x y. x <<= x && y /\ y <<= x && y`,
  ("@binding:Examples/ste.ml:67:4:QLE_RJOIN:0", {miz|!(x:quat) (y:quat).
    (x:quat) <<= (x:quat) && (y:quat) /\
    (y:quat) <<= (x:quat) && (y:quat) [1]
proof
  (X:quat) <<= (X:quat) && (X:quat) [2]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) && (ZERO:quat) [3]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (X:quat) && (ZERO:quat) [4]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) && (ONE:quat) [5]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (X:quat) && (ONE:quat) [6]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (X:quat) && (TOP:quat) [7]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (X:quat) && (TOP:quat) [8]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) && (X:quat) [9]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (ZERO:quat) && (X:quat) [10]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) && (ZERO:quat) [11]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) && (ONE:quat) [12]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (ZERO:quat) && (ONE:quat) [13]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (ZERO:quat) && (TOP:quat) [14]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (ZERO:quat) && (TOP:quat) [15]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) && (X:quat) [16]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (ONE:quat) && (X:quat) [17]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) && (ZERO:quat) [18]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (ONE:quat) && (ZERO:quat) [19]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) && (ONE:quat) [20]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (ONE:quat) && (TOP:quat) [21]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (ONE:quat) && (TOP:quat) [22]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) && (X:quat) [23]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (X:quat) <<= (TOP:quat) && (X:quat) [24]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) && (ZERO:quat) [25]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ZERO:quat) <<= (TOP:quat) && (ZERO:quat) [26]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) && (ONE:quat) [27]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (ONE:quat) <<= (TOP:quat) && (ONE:quat) [28]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
  (TOP:quat) <<= (TOP:quat) && (TOP:quat) [29]
    by REWRITE_TAC [qjoin; qle; quat_DISTINCT];
qed
  by MIZ3_HOL_BRANCHES [] 32 (REPEAT (then_ (MATCH_MP_TAC quat_INDUCT) (REPEAT CONJ_TAC))),2,2,3,4,5,6,7,8,9,10,11,11,12,13,14,15,16,17,18,19,20,20,21,22,23,24,25,26,27,28,29,29;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Choice expressions.                                                       *)
(* ------------------------------------------------------------------------- *)

let choice = new_definition
  `b >-> x = if b then x else X`;;

let QLE_CHOICE = Miz3_inline.prove
 (`(b >-> x) <<= y <=> b ==> x <<= y`,
  ("@binding:Examples/ste.ml:79:4:QLE_CHOICE:0", {miz|parameter b be bool;
parameter x y be quat;
((b:bool) >-> (x:quat)) <<= (y:quat) =
((b:bool) ==> (x:quat) <<= (y:quat)) [1]
proof
  (b:bool)
  ==> (x:quat) <<= (y:quat) = ((T:bool) ==> (x:quat) <<= (y:quat)) [2]
  proof
    assume (b:bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),3;
  ~(b:bool)
  ==> (X:quat) <<= (y:quat) = ((F:bool) ==> (x:quat) <<= (y:quat)) [4]
  proof
    assume ~(b:bool) [5];
    (X:quat) <<= (y:quat) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [qle]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),5,6;
  (if (b:bool) then (x:quat) else (X:quat)) <<= (y:quat) =
  ((b:bool) ==> (x:quat) <<= (y:quat)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [choice]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic type of trajectory formulas.                                        *)
(* ------------------------------------------------------------------------- *)

let trajform_INDUCT,trajform_RECURSION = define_type
 "trajform = Is_0 node
           | Is_1 node
           | Andj trajform trajform
           | When trajform propform
           | Next trajform";;

(* ------------------------------------------------------------------------- *)
(* Semantics.                                                                *)
(* ------------------------------------------------------------------------- *)

let tholds = new_recursive_definition trajform_RECURSION
  `(tholds (Is_0 nd) seq v <=> ZERO <<= seq 0 nd v) /\
   (tholds (Is_1 nd) seq v <=> ONE <<= seq 0 nd v) /\
   (tholds (Andj tf1 tf2) seq v <=> tholds tf1 seq v /\ tholds tf2 seq v) /\
   (tholds (When tf1 p) seq v <=> eval p v ==> tholds tf1 seq v) /\
   (tholds (Next(tf1)) seq v <=> tholds tf1 (\t. seq(t + 1)) v)`;;

(* ------------------------------------------------------------------------- *)
(* Defining sequence.                                                        *)
(* ------------------------------------------------------------------------- *)

let defseq = new_recursive_definition trajform_RECURSION
  `(defseq (Is_0 n) t nd v = ((n = nd) /\ (t = 0)) >-> ZERO) /\
   (defseq (Is_1 n) t nd v = ((n = nd) /\ (t = 0)) >-> ONE) /\
   (defseq (Andj tf1 tf2) t nd v = defseq tf1 t nd v && defseq tf2 t nd v) /\
   (defseq (When tf1 p) t nd v =  eval p v >-> defseq tf1 t nd v) /\
   (defseq (Next(tf1)) t nd v = ~(t = 0) >-> defseq tf1 (t - 1) nd v)`;;

(* ------------------------------------------------------------------------- *)
(* Proof of the key property.                                                *)
(* ------------------------------------------------------------------------- *)

let DEFSEQ_MINIMAL = Miz3_inline.prove
 (`!tf seq v. tholds tf seq v <=> !t nd. defseq tf t nd v <<= seq t nd v`,
  ("@binding:Examples/ste.ml:121:4:DEFSEQ_MINIMAL:0", {miz|!(tf:trajform) (seq:num->node->(num->bool)->quat) (v:num->bool).
    (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
    (tf:trajform)
    (seq:num->node->(num->bool)->quat)
    (v:num->bool) =
    (!(t:num) (nd:node).
         (defseq:trajform->num->node->(num->bool)->quat) (tf:trajform)
         (t:num)
         (nd:node)
         (v:num->bool) <<=
         (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
         (v:num->bool)) [1]
proof
  !(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
      (ZERO:quat) <<=
      (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
      (!(t:num) (nd:node).
           (((a:node) = (nd:node) /\ (t:num) = 0) >-> (ZERO:quat)) <<=
           (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
           (v:num->bool)) [2]
  proof
    let a be node;
    let seq be num->node->(num->bool)->quat;
    let v be num->bool;
    (ZERO:quat) <<=
    (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
    (!(t:num) (nd:node).
         (a:node) = (nd:node) /\ (t:num) = 0
         ==> (ZERO:quat) <<=
             (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
             (v:num->bool)) [3] by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [QLE_CHOICE]),3;
  !(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
      (ONE:quat) <<=
      (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
      (!(t:num) (nd:node).
           (((a:node) = (nd:node) /\ (t:num) = 0) >-> (ONE:quat)) <<=
           (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
           (v:num->bool)) [4]
  proof
    let a be node;
    let seq be num->node->(num->bool)->quat;
    let v be num->bool;
    (ONE:quat) <<=
    (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
    (!(t:num) (nd:node).
         (a:node) = (nd:node) /\ (t:num) = 0
         ==> (ONE:quat) <<=
             (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
             (v:num->bool)) [5] by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [QLE_CHOICE]),5;
  !(a0:trajform) (a1:trajform).
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a0:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a0:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool))) /\
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a1:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a1:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool)))
      ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
               ((tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                (a0:trajform)
                (seq:num->node->(num->bool)->quat)
                (v:num->bool) /\
                (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                (a1:trajform)
                (seq:num->node->(num->bool)->quat)
                (v:num->bool)) =
               (!(t:num) (nd:node).
                    (defseq:trajform->num->node->(num->bool)->quat)
                    (a0:trajform)
                    (t:num)
                    (nd:node)
                    (v:num->bool) &&
                    (defseq:trajform->num->node->(num->bool)->quat)
                    (a1:trajform)
                    (t:num)
                    (nd:node)
                    (v:num->bool) <<=
                    (seq:num->node->(num->bool)->quat) (t:num)
                    (nd:node)
                    (v:num->bool))) [6]
    by SIMP_TAC [QLE_LJOIN; FORALL_AND_THM];
  !(a0:trajform) (a1:propform).
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a0:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a0:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool)))
      ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
               ((eval:propform->(num->bool)->bool) (a1:propform)
                (v:num->bool)
                ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                    (a0:trajform)
                    (seq:num->node->(num->bool)->quat)
                    (v:num->bool)) =
               (!(t:num) (nd:node).
                    (eval:propform->(num->bool)->bool) (a1:propform)
                    (v:num->bool)
                    ==> (defseq:trajform->num->node->(num->bool)->quat)
                        (a0:trajform)
                        (t:num)
                        (nd:node)
                        (v:num->bool) <<=
                        (seq:num->node->(num->bool)->quat) (t:num)
                        (nd:node)
                        (v:num->bool))) [7] by MESON_TAC [];
  !(a0:trajform) (a1:propform).
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a0:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a0:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool)))
      ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
               ((eval:propform->(num->bool)->bool) (a1:propform)
                (v:num->bool)
                ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                    (a0:trajform)
                    (seq:num->node->(num->bool)->quat)
                    (v:num->bool)) =
               (!(t:num) (nd:node).
                    ((eval:propform->(num->bool)->bool) (a1:propform)
                     (v:num->bool) >->
                     (defseq:trajform->num->node->(num->bool)->quat)
                     (a0:trajform)
                     (t:num)
                     (nd:node)
                     (v:num->bool)) <<=
                    (seq:num->node->(num->bool)->quat) (t:num)
                    (nd:node)
                    (v:num->bool))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [QLE_CHOICE]),7;
  !(a:trajform) (seq:num->node->(num->bool)->quat) (v:num->bool).
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool)))
      ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
          (a:trajform)
          (\(t:num). (seq:num->node->(num->bool)->quat) ((t:num) + 1))
          (v:num->bool) =
          (!(t:num) (nd:node).
               (~((t:num) = 0) >->
                (defseq:trajform->num->node->(num->bool)->quat)
                (a:trajform)
                ((t:num) - 1)
                (nd:node)
                (v:num->bool)) <<=
               (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
               (v:num->bool)) [9]
  proof
    let a be trajform;
    let seq be num->node->(num->bool)->quat;
    let v be num->bool;
    assume !(seq:num->node->(num->bool)->quat) (v:num->bool).
               (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
               (a:trajform)
               (seq:num->node->(num->bool)->quat)
               (v:num->bool) =
               (!(t:num) (nd:node).
                    (defseq:trajform->num->node->(num->bool)->quat)
                    (a:trajform)
                    (t:num)
                    (nd:node)
                    (v:num->bool) <<=
                    (seq:num->node->(num->bool)->quat) (t:num)
                    (nd:node)
                    (v:num->bool)) [10];
    (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
    (a:trajform)
    (\(t:num). (seq:num->node->(num->bool)->quat) ((t:num) + 1))
    (v:num->bool) =
    ((!(nd:node).
          (~(0 = 0) >->
           (defseq:trajform->num->node->(num->bool)->quat) (a:trajform)
           (0 - 1)
           (nd:node)
           (v:num->bool)) <<=
          (seq:num->node->(num->bool)->quat) 0 (nd:node) (v:num->bool)) /\
     (!(t:num) (nd:node).
          (~((SUC:num->num) (t:num) = 0) >->
           (defseq:trajform->num->node->(num->bool)->quat) (a:trajform)
           ((SUC:num->num) (t:num) - 1)
           (nd:node)
           (v:num->bool)) <<=
          (seq:num->node->(num->bool)->quat) ((SUC:num->num) (t:num))
          (nd:node)
          (v:num->bool))) [11]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [QLE_CHOICE; NOT_SUC; ADD1; ADD_SUB]),10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let cases_lemma =\n  prove\n    ((parse_term \"(!t. P t) <=> P 0 /\\\\ !t. P(SUC t)\"),\n      (MESON_TAC [num_CASES])) in\nONCE_REWRITE_TAC [cases_lemma]"),10,11;
  !(a:trajform).
      (!(seq:num->node->(num->bool)->quat) (v:num->bool).
           (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
           (a:trajform)
           (seq:num->node->(num->bool)->quat)
           (v:num->bool) =
           (!(t:num) (nd:node).
                (defseq:trajform->num->node->(num->bool)->quat)
                (a:trajform)
                (t:num)
                (nd:node)
                (v:num->bool) <<=
                (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                (v:num->bool)))
      ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
               (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
               (a:trajform)
               (\(t:num).
                    (seq:num->node->(num->bool)->quat) ((t:num) + 1))
               (v:num->bool) =
               (!(t:num) (nd:node).
                    (~((t:num) = 0) >->
                     (defseq:trajform->num->node->(num->bool)->quat)
                     (a:trajform)
                     ((t:num) - 1)
                     (nd:node)
                     (v:num->bool)) <<=
                    (seq:num->node->(num->bool)->quat) (t:num)
                    (nd:node)
                    (v:num->bool))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),9;
  (!(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
       (ZERO:quat) <<=
       (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
       (!(t:num) (nd:node).
            (((a:node) = (nd:node) /\ (t:num) = 0) >-> (ZERO:quat)) <<=
            (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
            (v:num->bool))) /\
  (!(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
       (ONE:quat) <<=
       (seq:num->node->(num->bool)->quat) 0 (a:node) (v:num->bool) =
       (!(t:num) (nd:node).
            (((a:node) = (nd:node) /\ (t:num) = 0) >-> (ONE:quat)) <<=
            (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
            (v:num->bool))) /\
  (!(a0:trajform) (a1:trajform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a0:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a0:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool))) /\
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a1:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a1:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                ((tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                 (a0:trajform)
                 (seq:num->node->(num->bool)->quat)
                 (v:num->bool) /\
                 (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                 (a1:trajform)
                 (seq:num->node->(num->bool)->quat)
                 (v:num->bool)) =
                (!(t:num) (nd:node).
                     (defseq:trajform->num->node->(num->bool)->quat)
                     (a0:trajform)
                     (t:num)
                     (nd:node)
                     (v:num->bool) &&
                     (defseq:trajform->num->node->(num->bool)->quat)
                     (a1:trajform)
                     (t:num)
                     (nd:node)
                     (v:num->bool) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) /\
  (!(a0:trajform) (a1:propform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a0:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a0:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                ((eval:propform->(num->bool)->bool) (a1:propform)
                 (v:num->bool)
                 ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                     (a0:trajform)
                     (seq:num->node->(num->bool)->quat)
                     (v:num->bool)) =
                (!(t:num) (nd:node).
                     ((eval:propform->(num->bool)->bool) (a1:propform)
                      (v:num->bool) >->
                      (defseq:trajform->num->node->(num->bool)->quat)
                      (a0:trajform)
                      (t:num)
                      (nd:node)
                      (v:num->bool)) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) /\
  (!(a:trajform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                (a:trajform)
                (\(t:num).
                     (seq:num->node->(num->bool)->quat) ((t:num) + 1))
                (v:num->bool) =
                (!(t:num) (nd:node).
                     (~((t:num) = 0) >->
                      (defseq:trajform->num->node->(num->bool)->quat)
                      (a:trajform)
                      ((t:num) - 1)
                      (nd:node)
                      (v:num->bool)) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) [13]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),2,4,6,8,12;
  (!(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
       (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
       ((Is_0:node->trajform) (a:node))
       (seq:num->node->(num->bool)->quat)
       (v:num->bool) =
       (!(t:num) (nd:node).
            (defseq:trajform->num->node->(num->bool)->quat)
            ((Is_0:node->trajform) (a:node))
            (t:num)
            (nd:node)
            (v:num->bool) <<=
            (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
            (v:num->bool))) /\
  (!(a:node) (seq:num->node->(num->bool)->quat) (v:num->bool).
       (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
       ((Is_1:node->trajform) (a:node))
       (seq:num->node->(num->bool)->quat)
       (v:num->bool) =
       (!(t:num) (nd:node).
            (defseq:trajform->num->node->(num->bool)->quat)
            ((Is_1:node->trajform) (a:node))
            (t:num)
            (nd:node)
            (v:num->bool) <<=
            (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
            (v:num->bool))) /\
  (!(a0:trajform) (a1:trajform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a0:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a0:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool))) /\
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a1:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a1:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                ((Andj:trajform->trajform->trajform) (a0:trajform)
                (a1:trajform))
                (seq:num->node->(num->bool)->quat)
                (v:num->bool) =
                (!(t:num) (nd:node).
                     (defseq:trajform->num->node->(num->bool)->quat)
                     ((Andj:trajform->trajform->trajform) (a0:trajform)
                     (a1:trajform))
                     (t:num)
                     (nd:node)
                     (v:num->bool) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) /\
  (!(a0:trajform) (a1:propform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a0:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a0:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                ((When:trajform->propform->trajform) (a0:trajform)
                (a1:propform))
                (seq:num->node->(num->bool)->quat)
                (v:num->bool) =
                (!(t:num) (nd:node).
                     (defseq:trajform->num->node->(num->bool)->quat)
                     ((When:trajform->propform->trajform) (a0:trajform)
                     (a1:propform))
                     (t:num)
                     (nd:node)
                     (v:num->bool) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) /\
  (!(a:trajform).
       (!(seq:num->node->(num->bool)->quat) (v:num->bool).
            (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
            (a:trajform)
            (seq:num->node->(num->bool)->quat)
            (v:num->bool) =
            (!(t:num) (nd:node).
                 (defseq:trajform->num->node->(num->bool)->quat)
                 (a:trajform)
                 (t:num)
                 (nd:node)
                 (v:num->bool) <<=
                 (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                 (v:num->bool)))
       ==> (!(seq:num->node->(num->bool)->quat) (v:num->bool).
                (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                ((Next:trajform->trajform) (a:trajform))
                (seq:num->node->(num->bool)->quat)
                (v:num->bool) =
                (!(t:num) (nd:node).
                     (defseq:trajform->num->node->(num->bool)->quat)
                     ((Next:trajform->trajform) (a:trajform))
                     (t:num)
                     (nd:node)
                     (v:num->bool) <<=
                     (seq:num->node->(num->bool)->quat) (t:num)
                     (nd:node)
                     (v:num->bool)))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [defseq; tholds]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC trajform_INDUCT),14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Notion of a trajectory w.r.t. a next-state function.                      *)
(* ------------------------------------------------------------------------- *)

let trajectory = new_definition
  `trajectory next seq v <=> !t nd. next(seq t) nd v <<= seq (t + 1) nd v`;;

(* ------------------------------------------------------------------------- *)
(* Defining trajectory of a formula.                                         *)
(* ------------------------------------------------------------------------- *)

let deftraj = new_recursive_definition num_RECURSION
  `(deftraj step tf 0 nd v = defseq tf 0 nd v) /\
   (deftraj step tf (SUC t) nd v =
        defseq tf (SUC t) nd v && step(deftraj step tf t) nd v)`;;

(* ------------------------------------------------------------------------- *)
(* Obviously this is at least as strong as the defining sequence.            *)
(* ------------------------------------------------------------------------- *)

let DEFTRAJ_DEFSEQ = Miz3_inline.prove
 (`!tf t nd v. defseq tf t nd v <<= deftraj step tf t nd v`,
  ("@binding:Examples/ste.ml:154:4:DEFTRAJ_DEFSEQ:0", {miz|parameter step be (node->(num->bool)->quat)->node->(num->bool)->quat;
!(tf:trajform) (t:num) (nd:node) (v:num->bool).
    (defseq:trajform->num->node->(num->bool)->quat) (tf:trajform)
    (t:num)
    (nd:node)
    (v:num->bool) <<=
    (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
    (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
    (tf:trajform)
    (t:num)
    (nd:node)
    (v:num->bool) [1]
proof
  let tf be trajform;
  !(nd:node) (v:num->bool).
      (defseq:trajform->num->node->(num->bool)->quat) (tf:trajform) 0
      (nd:node)
      (v:num->bool) <<=
      (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
      (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
      (tf:trajform)
      0
      (nd:node)
      (v:num->bool) [2] by REWRITE_TAC [deftraj; QLE_REFL; QLE_RJOIN];
  !(t:num).
      (!(nd:node) (v:num->bool).
           (defseq:trajform->num->node->(num->bool)->quat)
           (tf:trajform)
           (t:num)
           (nd:node)
           (v:num->bool) <<=
           (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
           (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
           (tf:trajform)
           (t:num)
           (nd:node)
           (v:num->bool))
      ==> (!(nd:node) (v:num->bool).
               (defseq:trajform->num->node->(num->bool)->quat)
               (tf:trajform)
               ((SUC:num->num) (t:num))
               (nd:node)
               (v:num->bool) <<=
               (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (tf:trajform)
               ((SUC:num->num) (t:num))
               (nd:node)
               (v:num->bool)) [3]
  proof
    let t be num;
    assume !(nd:node) (v:num->bool).
               (defseq:trajform->num->node->(num->bool)->quat)
               (tf:trajform)
               (t:num)
               (nd:node)
               (v:num->bool) <<=
               (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (tf:trajform)
               (t:num)
               (nd:node)
               (v:num->bool) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [deftraj; QLE_REFL; QLE_RJOIN]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* ...and it is indeed a trajectory.                                         *)
(* ------------------------------------------------------------------------- *)

let TRAJECTORY_DEFTRAJ = Miz3_inline.prove
 (`!step tf v. trajectory step (deftraj step tf) v`,
  ("@binding:Examples/ste.ml:163:4:TRAJECTORY_DEFTRAJ:0", {miz|!(step:(node->(num->bool)->quat)->node->(num->bool)->quat) (tf:trajform) 
    (v:num->bool).
    (trajectory:((node->(num->bool)->quat)->node->(num->bool)->quat)->(num->node->(num->bool)->quat)->(num->bool)->bool)
    (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
    ((deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
     (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
    (tf:trajform))
    (v:num->bool) [1]
proof
  let step be (node->(num->bool)->quat)->node->(num->bool)->quat;
  let tf be trajform;
  let v be num->bool;
  !(t:num) (nd:node).
      (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
      ((deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
       (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
       (tf:trajform)
      (t:num))
      (nd:node)
      (v:num->bool) <<=
      (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
      (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
      (tf:trajform)
      ((t:num) + 1)
      (nd:node)
      (v:num->bool) [2] by REWRITE_TAC [GSYM ADD1; deftraj; QLE_RJOIN];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [trajectory]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Monotonicity of next-state function.                                      *)
(* ------------------------------------------------------------------------- *)

let monotonic = new_definition
 `monotonic next v <=>
   !s1 s2. (!nd. s1 nd v <<= s2 nd v) ==> !nd. next s1 nd v <<= next s2 nd v`;;

(* ------------------------------------------------------------------------- *)
(* Minimality property of defining trajectory (needs monotonicity).          *)
(* ------------------------------------------------------------------------- *)

let DEFTRAJ_MINIMAL = Miz3_inline.prove
 (`!step v.
      monotonic step v
      ==> !tf seq. trajectory step seq v
                   ==> (tholds tf seq v <=>
                        !t nd. deftraj step tf t nd v <<= seq t nd v)`,
  ("@binding:Examples/ste.ml:180:4:DEFTRAJ_MINIMAL:0", {miz|!(step:(node->(num->bool)->quat)->node->(num->bool)->quat) 
    (v:num->bool).
    (monotonic:((node->(num->bool)->quat)->node->(num->bool)->quat)->(num->bool)->bool)
    (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
    (v:num->bool)
    ==> (!(tf:trajform) (seq:num->node->(num->bool)->quat).
             (trajectory:((node->(num->bool)->quat)->node->(num->bool)->quat)->(num->node->(num->bool)->quat)->(num->bool)->bool)
             (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
             (seq:num->node->(num->bool)->quat)
             (v:num->bool)
             ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
                 (tf:trajform)
                 (seq:num->node->(num->bool)->quat)
                 (v:num->bool) =
                 (!(t:num) (nd:node).
                      (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
                      (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                      (tf:trajform)
                      (t:num)
                      (nd:node)
                      (v:num->bool) <<=
                      (seq:num->node->(num->bool)->quat) (t:num)
                      (nd:node)
                      (v:num->bool))) [1]
proof
  !(step:(node->(num->bool)->quat)->node->(num->bool)->quat) 
      (tf:trajform) (seq:num->node->(num->bool)->quat) (v:num->bool).
      (!(t:num) (nd:node).
           (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
           ((seq:num->node->(num->bool)->quat) (t:num))
           (nd:node)
           (v:num->bool) <<=
           (seq:num->node->(num->bool)->quat) ((t:num) + 1) (nd:node)
           (v:num->bool))
      ==> (!(s1:node->(num->bool)->quat) (s2:node->(num->bool)->quat) 
               (nd:node).
               (!(nd:node).
                    (s1:node->(num->bool)->quat) (nd:node)
                    (v:num->bool) <<=
                    (s2:node->(num->bool)->quat) (nd:node)
                    (v:num->bool))
               ==> (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (s1:node->(num->bool)->quat)
                   (nd:node)
                   (v:num->bool) <<=
                   (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (s2:node->(num->bool)->quat)
                   (nd:node)
                   (v:num->bool))
      ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
          (tf:trajform)
          (seq:num->node->(num->bool)->quat)
          (v:num->bool) =
          (!(t:num) (nd:node).
               (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (tf:trajform)
               (t:num)
               (nd:node)
               (v:num->bool) <<=
               (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
               (v:num->bool)) [2]
  proof
    let step be (node->(num->bool)->quat)->node->(num->bool)->quat;
    let tf be trajform;
    let seq be num->node->(num->bool)->quat;
    let v be num->bool;
    assume !(t:num) (nd:node).
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               ((seq:num->node->(num->bool)->quat) (t:num))
               (nd:node)
               (v:num->bool) <<=
               (seq:num->node->(num->bool)->quat) ((t:num) + 1)
               (nd:node)
               (v:num->bool) [3];
    assume !(s1:node->(num->bool)->quat) (s2:node->(num->bool)->quat) 
               (nd:node).
               (!(nd:node).
                    (s1:node->(num->bool)->quat) (nd:node)
                    (v:num->bool) <<=
                    (s2:node->(num->bool)->quat) (nd:node)
                    (v:num->bool))
               ==> (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (s1:node->(num->bool)->quat)
                   (nd:node)
                   (v:num->bool) <<=
                   (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (s2:node->(num->bool)->quat)
                   (nd:node)
                   (v:num->bool) [4];
    (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
    (tf:trajform)
    (seq:num->node->(num->bool)->quat)
    (v:num->bool)
    ==> (!(t:num) (nd:node).
             (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
             (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
             (tf:trajform)
             (t:num)
             (nd:node)
             (v:num->bool) <<=
             (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
             (v:num->bool)) [5]
    proof
      assume (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
             (tf:trajform)
             (seq:num->node->(num->bool)->quat)
             (v:num->bool) [6];
      !(nd:node).
          (defseq:trajform->num->node->(num->bool)->quat) (tf:trajform)
          0
          (nd:node)
          (v:num->bool) <<=
          (seq:num->node->(num->bool)->quat) 0 (nd:node) (v:num->bool) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DEFSEQ_MINIMAL; QLE_TRANS; ADD1]),4,3,6;
      !(nd:node).
          (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
          (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
          (tf:trajform)
          0
          (nd:node)
          (v:num->bool) <<=
          (seq:num->node->(num->bool)->quat) 0 (nd:node) (v:num->bool) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [deftraj; QLE_LJOIN]),4,3,6,7;
      !(t:num).
          (!(nd:node).
               (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (tf:trajform)
               (t:num)
               (nd:node)
               (v:num->bool) <<=
               (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
               (v:num->bool))
          ==> (!(nd:node).
                   (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
                   (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (tf:trajform)
                   ((SUC:num->num) (t:num))
                   (nd:node)
                   (v:num->bool) <<=
                   (seq:num->node->(num->bool)->quat)
                   ((SUC:num->num) (t:num))
                   (nd:node)
                   (v:num->bool)) [9]
      proof
        let t be num;
        assume !(nd:node).
                   (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
                   (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
                   (tf:trajform)
                   (t:num)
                   (nd:node)
                   (v:num->bool) <<=
                   (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
                   (v:num->bool) [10];
        !(nd:node).
            (defseq:trajform->num->node->(num->bool)->quat)
            (tf:trajform)
            ((SUC:num->num) (t:num))
            (nd:node)
            (v:num->bool) <<=
            (seq:num->node->(num->bool)->quat) ((SUC:num->num) (t:num))
            (nd:node)
            (v:num->bool) /\
            (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
            ((deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
             (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
             (tf:trajform)
            (t:num))
            (nd:node)
            (v:num->bool) <<=
            (seq:num->node->(num->bool)->quat) ((SUC:num->num) (t:num))
            (nd:node)
            (v:num->bool) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [DEFSEQ_MINIMAL; QLE_TRANS; ADD1]),4,3,6,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [deftraj; QLE_LJOIN]),4,3,6,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),4,3,6,8,9;
    (!(t:num) (nd:node).
         (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
         (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
         (tf:trajform)
         (t:num)
         (nd:node)
         (v:num->bool) <<=
         (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
         (v:num->bool))
    ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
        (tf:trajform)
        (seq:num->node->(num->bool)->quat)
        (v:num->bool) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [DEFSEQ_MINIMAL; DEFTRAJ_DEFSEQ; QLE_TRANS]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,5,12;
  !(step:(node->(num->bool)->quat)->node->(num->bool)->quat) 
      (v:num->bool) (tf:trajform) (seq:num->node->(num->bool)->quat).
      (!(s1:node->(num->bool)->quat) (s2:node->(num->bool)->quat) 
           (nd:node).
           (!(nd:node).
                (s1:node->(num->bool)->quat) (nd:node) (v:num->bool) <<=
                (s2:node->(num->bool)->quat) (nd:node) (v:num->bool))
           ==> (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (s1:node->(num->bool)->quat)
               (nd:node)
               (v:num->bool) <<=
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (s2:node->(num->bool)->quat)
               (nd:node)
               (v:num->bool))
      ==> (!(t:num) (nd:node).
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               ((seq:num->node->(num->bool)->quat) (t:num))
               (nd:node)
               (v:num->bool) <<=
               (seq:num->node->(num->bool)->quat) ((t:num) + 1)
               (nd:node)
               (v:num->bool))
      ==> (tholds:trajform->(num->node->(num->bool)->quat)->(num->bool)->bool)
          (tf:trajform)
          (seq:num->node->(num->bool)->quat)
          (v:num->bool) =
          (!(t:num) (nd:node).
               (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
               (step:(node->(num->bool)->quat)->node->(num->bool)->quat)
               (tf:trajform)
               (t:num)
               (nd:node)
               (v:num->bool) <<=
               (seq:num->node->(num->bool)->quat) (t:num) (nd:node)
               (v:num->bool)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [monotonic; trajectory; RIGHT_IMP_FORALL_THM]),13;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic semantic notion in STE.                                             *)
(* ------------------------------------------------------------------------- *)

let ste = new_definition
  `(A >~~> C) ckt v <=>
      !seq. trajectory ckt seq v /\ tholds A seq v ==> tholds C seq v`;;

(* ------------------------------------------------------------------------- *)
(* The "fundamental theorem of STE".                                         *)
(* ------------------------------------------------------------------------- *)

let STE_THM = Miz3_inline.prove
 (`monotonic ckt v
   ==> ((A >~~> C) ckt v <=> !t nd. defseq C t nd v <<= deftraj ckt A t nd v)`,
  ("@binding:Examples/ste.ml:204:4:STE_THM:0", {miz|parameter C A be trajform;
parameter ckt be (node->(num->bool)->quat)->node->(num->bool)->quat;
parameter v be num->bool;
(monotonic:((node->(num->bool)->quat)->node->(num->bool)->quat)->(num->bool)->bool)
(ckt:(node->(num->bool)->quat)->node->(num->bool)->quat)
(v:num->bool)
==> ((A:trajform) >~~> (C:trajform))
    (ckt:(node->(num->bool)->quat)->node->(num->bool)->quat)
    (v:num->bool) =
    (!(t:num) (nd:node).
         (defseq:trajform->num->node->(num->bool)->quat) (C:trajform)
         (t:num)
         (nd:node)
         (v:num->bool) <<=
         (deftraj:((node->(num->bool)->quat)->node->(num->bool)->quat)->trajform->num->node->(num->bool)->quat)
         (ckt:(node->(num->bool)->quat)->node->(num->bool)->quat)
         (A:trajform)
         (t:num)
         (nd:node)
         (v:num->bool)) [1] by MESON_TAC
  [ste;
  DEFTRAJ_MINIMAL;
  DEFSEQ_MINIMAL;
  DEFTRAJ_DEFSEQ;
  TRAJECTORY_DEFTRAJ;
  QLE_TRANS];
|miz}));;

(* ========================================================================= *)
(* Mizar Light proof of duality in projective geometry.                      *)
(* ========================================================================= *)

current_prover := standard_prover;;

(* ------------------------------------------------------------------------- *)
(* Axioms for projective geometry.                                           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("ON",(11,"right"));;

let projective = new_definition
 `projective((ON):Point->Line->bool) <=>
        (!p p'. ~(p = p') ==> ?!l. p ON l /\ p' ON l) /\
        (!l l'. ?p. p ON l /\ p ON l') /\
        (?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
                    ~(?l. p ON l /\ p' ON l /\ p'' ON l)) /\
        (!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
                        p ON l /\ p' ON l /\ p'' ON l)`;;

(* ------------------------------------------------------------------------- *)
(* To get round extreme slowness of MESON for one situation.                 *)
(* ------------------------------------------------------------------------- *)

let USE_PROJ_TAC [prth; proj_def] =
  REWRITE_TAC[REWRITE_RULE[proj_def] prth];;

(* ------------------------------------------------------------------------- *)
(* The main result, via two lemmas.                                          *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1 = (Miz3_inline.theorem "@binding:Mizarlight/duality.ml:33:4:LEMMA_1:0" {miz|!((ON):Point->Line->bool).
    (projective:(Point->Line->bool)->bool) ((ON):Point->Line->bool)
    ==> (!(p:Point). ?(l:Line). (p:Point) ON (l:Line)) [1] by exec_tactic "steps ([fix [\"(ON):Point->Line->bool\"];\n  assume \"projective(ON)\" at 0;\n  have \"!p p'. ~(p = p') ==> ?!l. p ON l /\\\\ p' ON l\"\n    at 1 from [0] by [projective] using USE_PROJ_TAC;\n  have \"?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                    ~(?l. p ON l /\\\\ p' ON l /\\\\ p'' ON l)\"\n    at 3 from [0] by [projective] using USE_PROJ_TAC;\n  fix [\"p:Point\"];\n  consider [\"q:Point\"; \"q':Point\"] st \"~(q = q')\" from [3];\n  so have \"~(p = q) \\/ ~(p = q')\";\n  so consider [\"l:Line\"] st \"p ON l\" from [1];\n  take [\"l\"];\n  qed])";
|miz});;

let LEMMA_2 = (Miz3_inline.theorem "@binding:Mizarlight/duality.ml:49:4:LEMMA_2:0" {miz|!((ON):Point->Line->bool).
    (projective:(Point->Line->bool)->bool) ((ON):Point->Line->bool)
    ==> (!(p1:Point) (p2:Point) (q:Point) (l:Line) (l1:Line) (l2:Line).
             (p1:Point) ON (l:Line) /\
             (p2:Point) ON (l:Line) /\
             (p1:Point) ON (l1:Line) /\
             (p2:Point) ON (l2:Line) /\
             (q:Point) ON (l2:Line) /\
             ~((q:Point) ON (l:Line)) /\
             ~((p1:Point) = (p2:Point))
             ==> ~((l1:Line) = (l2:Line))) [1] by exec_tactic "steps ([fix [\"(ON):Point->Line->bool\"];\n  assume \"projective(ON)\" at 0;\n  have \"!p p'. ~(p = p') ==> ?!l. p ON l /\\\\ p' ON l\"\n    at 1 from [0] by [projective] using USE_PROJ_TAC;\n  fix [\"p1:Point\"; \"p2:Point\"; \"q:Point\"; \"l:Line\"; \"l1:Line\"; \"l2:Line\"];\n  assume \"p1 ON l\" at 5;\n  assume \"p2 ON l\" at 6;\n  assume \"p1 ON l1\" at 7;\n  assume \"p2 ON l2\" at 9;\n  assume \"q ON l2\" at 10;\n  assume \"~(q ON l)\" at 11;\n  assume \"~(p1 = p2)\" at 12;\n  assume \"l1 = l2\" at 13;\n  so have \"p1 ON l2\" from [7];\n  so have \"l = l2\" from [1;5;6;9;12];\n  hence contradiction from [10;11]])";
|miz});;

let PROJECTIVE_DUALITY = (Miz3_inline.theorem "@binding:Mizarlight/duality.ml:71:4:PROJECTIVE_DUALITY:0" {miz|!((ON):Point->Line->bool).
    (projective:(Point->Line->bool)->bool) ((ON):Point->Line->bool)
    ==> (projective:(Line->Point->bool)->bool)
        (\(l:Line) (p:Point). (p:Point) ON (l:Line)) [1] by exec_tactic "steps ([fix [\"(ON):Point->Line->bool\"];\n  assume \"projective(ON)\" at 0;\n  have \"!p p'. ~(p = p') ==> ?!l. p ON l /\\\\ p' ON l\"\n    at 1 from [0] by [projective] using USE_PROJ_TAC;\n  have \"!l l'. ?p. p ON l /\\\\ p ON l'\"\n    at 2 from [0] by [projective] using USE_PROJ_TAC;\n  have \"?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                    ~(?l. p ON l /\\\\ p' ON l /\\\\ p'' ON l)\"\n    at 3 from [0] by [projective] using USE_PROJ_TAC;\n  have \"!l. ?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                        p ON l /\\\\ p' ON l /\\\\ p'' ON l\"\n    at 4 from [0] by [projective] using USE_PROJ_TAC;\n(* dual of axiom 1 *)\n  have \"!l1 l2. ~(l1 = l2) ==> ?!p. p ON l1 /\\\\ p ON l2\" at 5\n  proof\n   [fix [\"l1:Line\"; \"l2:Line\"];\n    assume \"~(l1 = l2)\" at 6;\n    consider [\"p:Point\"] st \"p ON l1 /\\\\ p ON l2\" at 7 from [2];\n    have \"!p'. p' ON l1 /\\\\ p' ON l2 ==> (p' = p)\"\n    proof\n     [fix [\"p':Point\"];\n      assume \"p' ON l1 /\\\\ p' ON l2\" at 8;\n      assume \"~(p' = p)\";\n      so have \"l1 = l2\" from [1;7;8];\n      hence contradiction from [6]];\n    qed from [7]];\n(* dual of axiom 2 *)\n  have \"!p1 p2. ?l. p1 ON l /\\\\ p2 ON l\" at 9\n  proof\n   [fix [\"p1:Point\"; \"p2:Point\"];\n    per cases\n     [[suppose \"p1 = p2\";\n       qed from [0] by [LEMMA_1]];\n      [suppose \"~(p1 = p2)\";\n       qed from [1]]]];\n(* dual of axiom 3 *)\n  have \"?l1 l2 l3. ~(l1 = l2) /\\\\ ~(l2 = l3) /\\\\ ~(l1 = l3) /\\\\\n                    ~(?p. p ON l1 /\\\\ p ON l2 /\\\\ p ON l3)\" at 10\n  proof\n   [consider [\"p1:Point\"; \"p2:Point\"; \"p3:Point\"] st\n      \"~(p1 = p2) /\\\\ ~(p2 = p3) /\\\\ ~(p1 = p3) /\\\\\n                    ~(?l. p1 ON l /\\\\ p2 ON l /\\\\ p3 ON l)\" from [3] at 11;\n    have \"~(p1 = p3)\" from [11];\n    so consider [\"l1:Line\"] st \"p1 ON l1 /\\\\ p3 ON l1 /\\\\\n        !l'. p1 ON l' /\\\\ p3 ON l' ==> (l1 = l')\" from [1] at 12;\n    have \"~(p2 = p3)\" from [11];\n    so consider [\"l2:Line\"] st \"p2 ON l2 /\\\\ p3 ON l2 /\\\\\n        !l'. p2 ON l' /\\\\ p3 ON l' ==> (l2 = l')\" from [1] at 13;\n    have \"~(p1 = p2)\" from [11];\n    so consider [\"l3:Line\"] st \"p1 ON l3 /\\\\ p2 ON l3 /\\\\\n        !l'. p1 ON l' /\\\\ p2 ON l' ==> (l3 = l')\" from [1] at 14;\n    take [\"l1\"; \"l2\"; \"l3\"];\n    thus \"~(l1 = l2) /\\\\ ~(l2 = l3) /\\\\ ~(l1 = l3)\" from [11;12;13;14] at 15;\n    assume \"?q. q ON l1 /\\\\ q ON l2 /\\\\ q ON l3\";\n    so consider [\"q:Point\"] st \"q ON l1 /\\\\ q ON l2 /\\\\ q ON l3\";\n    so have \"(p1 = q) /\\\\ (p2 = q) /\\\\ (p3 = q)\" from [5;12;13;14;15];\n    hence contradiction from [11]];\n(* dual of axiom 4 *)\n  have \"!p0. ?l0 L1 L2. ~(l0 = L1) /\\\\ ~(L1 = L2) /\\\\ ~(l0 = L2) /\\\\\n                        p0 ON l0 /\\\\ p0 ON L1 /\\\\ p0 ON L2\"\n  proof\n   [fix [\"p0:Point\"];\n    consider [\"l0:Line\"] st \"p0 ON l0\" from [0] by [LEMMA_1] at 16;\n    consider [\"p:Point\"] st \"~(p = p0) /\\\\ p ON l0\" from [4] at 17;\n    consider [\"q:Point\"] st \"~(q ON l0)\" from [3] at 18;\n    so consider [\"l1:Line\"] st \"p ON l1 /\\\\ q ON l1\" from [1;16] at 19;\n    consider [\"r:Point\"] st \"r ON l1 /\\\\ ~(r = p) /\\\\ ~(r = q)\" at 20\n    proof\n     [consider [\"r1:Point\"; \"r2:Point\"; \"r3:Point\"] st\n       \"~(r1 = r2) /\\\\ ~(r2 = r3) /\\\\ ~(r1 = r3) /\\\\\n                        r1 ON l1 /\\\\ r2 ON l1 /\\\\ r3 ON l1\" from [4] at 21;\n      so have \"~(r1 = p) /\\\\ ~(r1 = q) \\/\n        ~(r2 = p) /\\\\ ~(r2 = q) \\/\n        ~(r3 = p) /\\\\ ~(r3 = q)\";\n      qed from [21]];\n    have \"~(p0 ON l1)\" at 22\n    proof\n     [assume \"p0 ON l1\";\n      so have \"l1 = l0\" from [1;16;17;19];\n      qed from [18;19]];\n    so have \"~(p0 = r)\" from [20];\n    so consider [\"L1:Line\"] st \"r ON L1 /\\\\ p0 ON L1\" from [1] at 23;\n    consider [\"L2:Line\"] st \"q ON L2 /\\\\ p0 ON L2\" from [1;16;18] at 24;\n    take [\"l0\"; \"L1\"; \"L2\"];\n    thus \"~(l0 = L1)\" from [0;17;19;20;22;23] by [LEMMA_2];\n    thus \"~(L1 = L2)\" from [0;19;20;22;23;24] by [LEMMA_2];\n    thus \"~(l0 = L2)\" from [18;24];\n    thus \"p0 ON l0 /\\\\ p0 ON L2 /\\\\ p0 ON L1\" from [16;24;23]];\n  qed from [5;9;10] by [projective]])";
|miz});;

current_prover := sketch_prover;;

let PROJECTIVE_DUALITY = (Miz3_inline.theorem "@binding:Mizarlight/duality.ml:165:4:PROJECTIVE_DUALITY:0" {miz|!((ON):Point->Line->bool).
    (projective:(Point->Line->bool)->bool) ((ON):Point->Line->bool) =
    (projective:(Line->Point->bool)->bool)
    (\(l:Line) (p:Point). (p:Point) ON (l:Line)) [1] by exec_tactic "steps ([have \"!(ON):Point->Line->bool. projective(ON) ==> projective (\\l p. p ON l)\"\n  proof\n   [fix [\"(ON):Point->Line->bool\"];\n    assume \"projective(ON)\";\n    have \"!p p'. ~(p = p') ==> ?!l. p ON l /\\\\ p' ON l\" at 1;\n    have \"!l l'. ?p. p ON l /\\\\ p ON l'\" at 2;\n    have \"?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                     ~(?l. p ON l /\\\\ p' ON l /\\\\ p'' ON l)\" at 3;\n    have \"!l. ?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                         p ON l /\\\\ p' ON l /\\\\ p'' ON l\" at 4;\n  (* dual of axiom 1 *)\n    have \"!l1 l2. ~(l1 = l2) ==> ?!p. p ON l1 /\\\\ p ON l2\"\n    proof\n     [fix [\"l1:Line\"; \"l2:Line\"];\n      otherwise have \"?p p'. ~(l1 = l2) /\\\\ ~(p = p') /\\\\\n        p ON l1 /\\\\ p' ON l1 /\\\\ p ON l2 /\\\\ p' ON l2\";\n      so have \"l1 = l2\" from [1];\n      hence contradiction];\n  (* dual of axiom 2 *)\n    have \"!p1 p2. ?l. p1 ON l /\\\\ p2 ON l\"\n    proof\n     [fix [\"p1:Point\"; \"p2:Point\"];\n      qed from [1]];\n  (* dual of axiom 3 *)\n    have \"?l1 l2 l3. ~(l1 = l2) /\\\\ ~(l2 = l3) /\\\\ ~(l1 = l3) /\\\\\n                     ~(?p. p ON l1 /\\\\ p ON l2 /\\\\ p ON l3)\"\n    proof\n     [consider [\"p1:Point\"; \"p2:Point\"; \"p3:Point\"] st\n        \"~(p1 = p2) /\\\\ ~(p2 = p3) /\\\\ ~(p1 = p3) /\\\\\n         ~(?l. p1 ON l /\\\\ p2 ON l /\\\\ p3 ON l)\" from [3];\n      consider [\"l1:Line\"] st \"p1 ON l1 /\\\\ p3 ON l1 /\\\\\n         !l'. p1 ON l' /\\\\ p3 ON l' ==> (l1 = l')\" from [1];\n      consider [\"l2:Line\"] st \"p2 ON l2 /\\\\ p3 ON l2 /\\\\\n         !l'. p2 ON l' /\\\\ p3 ON l' ==> (l2 = l')\" from [1];\n      consider [\"l3:Line\"] st \"p1 ON l3 /\\\\ p2 ON l3 /\\\\\n         !l'. p1 ON l' /\\\\ p2 ON l' ==> (l3 = l')\" from [1];\n      take [\"l1\"; \"l2\"; \"l3\"];\n      thus \"~(l1 = l2) /\\\\ ~(l2 = l3) /\\\\ ~(l1 = l3)\";\n      assume \"?q. q ON l1 /\\\\ q ON l2 /\\\\ q ON l3\";\n      so consider [\"q:Point\"] st \"q ON l1 /\\\\ q ON l2 /\\\\ q ON l3\";\n      have \"(q = p1) \\/ (q = p2) \\/ (q = p3)\";\n      so have \"p1 ON l2 \\/ p2 ON l1 \\/ p3 ON l3\";\n      hence contradiction];\n  (* dual of axiom 4 *)\n    have \"!O. ?OP OQ OR. ~(OP = OQ) /\\\\ ~(OQ = OR) /\\\\ ~(OP = OR) /\\\\\n                         O ON OP /\\\\ O ON OQ /\\\\ O ON OR\"\n    proof\n     [fix [\"O:Point\"];\n      consider [\"OP:Line\"] st \"O ON OP\";\n      consider [\"P:Point\"] st \"~(P = O) /\\\\ P ON OP\";\n      have \"?Q:Point. ~(Q ON OP)\"\n      proof\n       [otherwise have \"!Q:Point. Q ON OP\";\n        so have \"~(?p p' p''. ~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n                    ~(?l. p ON l /\\\\ p' ON l /\\\\ p'' ON l))\";\n        hence contradiction from [3]];\n      so consider [\"Q:Point\"] st \"~(Q ON OP)\";\n      consider [\"l:Line\"] st \"P ON l /\\\\ Q ON l\" from [1];\n      consider [\"R:Point\"] st \"R ON l /\\\\ ~(R = P) /\\\\ ~(R = Q)\" from [4];\n      have \"~(P = Q) /\\\\ ~(R = P) /\\\\ ~(R = Q)\";\n      consider [\"OQ:Line\"] st \"O ON OQ /\\\\ Q ON OQ\";\n      consider [\"OR:Line\"] st \"O ON OR /\\\\ R ON OR\";\n      take [\"OP\"; \"OQ\"; \"OR\"];\n      thus \"~(OP = OQ)\"\n      proof\n       [otherwise have \"OP = OQ\";\n        hence contradiction];\n      thus \"~(OQ = OR)\";\n      thus \"~(OP = OR)\";\n      thus \"O ON OP /\\\\ O ON OQ /\\\\ O ON OR\"];\n    qed];\n  have \"!(ON):Point->Line->bool. projective (\\l p. p ON l) ==> projective(ON)\";\n  qed])";
|miz});;


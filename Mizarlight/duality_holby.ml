(* ========================================================================= *)
(* Mizar Light proof of duality in projective geometry.                      *)
(* ========================================================================= *)

let holby_prover =
  fun ths (asl,w as gl) -> ACCEPT_TAC(HOL_BY ths w) gl;;

current_prover := holby_prover;;

(* ------------------------------------------------------------------------- *)
(* To avoid adding any axioms, pick a simple model: the Fano plane.          *)
(* ------------------------------------------------------------------------- *)

let Line_INDUCT,Line_RECURSION = define_type
 "Line = Line_1 | Line_2 | Line_3 | Line_4 |
         Line_5 | Line_6 | Line_7";;

let Point_INDUCT,Point_RECURSION = define_type
 "Point = Point_1 | Point_2 | Point_3 | Point_4 |
          Point_5 | Point_6 | Point_7";;

let Point_DISTINCT = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:22:4:Point_DISTINCT:0" {miz|~((Point_1:Point) = (Point_2:Point)) /\
~((Point_1:Point) = (Point_3:Point)) /\
~((Point_1:Point) = (Point_4:Point)) /\
~((Point_1:Point) = (Point_5:Point)) /\
~((Point_1:Point) = (Point_6:Point)) /\
~((Point_1:Point) = (Point_7:Point)) /\
~((Point_2:Point) = (Point_3:Point)) /\
~((Point_2:Point) = (Point_4:Point)) /\
~((Point_2:Point) = (Point_5:Point)) /\
~((Point_2:Point) = (Point_6:Point)) /\
~((Point_2:Point) = (Point_7:Point)) /\
~((Point_3:Point) = (Point_4:Point)) /\
~((Point_3:Point) = (Point_5:Point)) /\
~((Point_3:Point) = (Point_6:Point)) /\
~((Point_3:Point) = (Point_7:Point)) /\
~((Point_4:Point) = (Point_5:Point)) /\
~((Point_4:Point) = (Point_6:Point)) /\
~((Point_4:Point) = (Point_7:Point)) /\
~((Point_5:Point) = (Point_6:Point)) /\
~((Point_5:Point) = (Point_7:Point)) /\
~((Point_6:Point) = (Point_7:Point)) [1] by ACCEPT_TAC (distinctness "Point");
|miz});;

let Line_DISTINCT = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:24:4:Line_DISTINCT:0" {miz|~((Line_1:Line) = (Line_2:Line)) /\
~((Line_1:Line) = (Line_3:Line)) /\
~((Line_1:Line) = (Line_4:Line)) /\
~((Line_1:Line) = (Line_5:Line)) /\
~((Line_1:Line) = (Line_6:Line)) /\
~((Line_1:Line) = (Line_7:Line)) /\
~((Line_2:Line) = (Line_3:Line)) /\
~((Line_2:Line) = (Line_4:Line)) /\
~((Line_2:Line) = (Line_5:Line)) /\
~((Line_2:Line) = (Line_6:Line)) /\
~((Line_2:Line) = (Line_7:Line)) /\
~((Line_3:Line) = (Line_4:Line)) /\
~((Line_3:Line) = (Line_5:Line)) /\
~((Line_3:Line) = (Line_6:Line)) /\
~((Line_3:Line) = (Line_7:Line)) /\
~((Line_4:Line) = (Line_5:Line)) /\
~((Line_4:Line) = (Line_6:Line)) /\
~((Line_4:Line) = (Line_7:Line)) /\
~((Line_5:Line) = (Line_6:Line)) /\
~((Line_5:Line) = (Line_7:Line)) /\
~((Line_6:Line) = (Line_7:Line)) [1] by ACCEPT_TAC (distinctness "Line");
|miz});;

let fano_incidence =
  [1,1; 1,2; 1,3; 2,1; 2,4; 2,5; 3,1; 3,6; 3,7; 4,2; 4,4;
   4,6; 5,2; 5,5; 5,7; 6,3; 6,4; 6,7; 7,3; 7,5; 7,6];;

let fano_point i = mk_const("Point_"^string_of_int i,[])
and fano_line i = mk_const("Line_"^string_of_int i,[]);;

let p = `p:Point` and l = `l:Line` ;;

let fano_clause (i,j) =
  mk_conj(mk_eq(p,fano_point i),mk_eq(l,fano_line j));;

(* ------------------------------------------------------------------------- *)
(* Define the incidence relation "ON" from "fano_incidence"                  *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("ON",(11,"right"));;

let ON = new_definition
 `(p:Point) ON (l:Line) <=>
        (p = Point_1 /\ l = Line_1) \/
        (p = Point_1 /\ l = Line_2) \/
        (p = Point_1 /\ l = Line_3) \/
        (p = Point_2 /\ l = Line_1) \/
        (p = Point_2 /\ l = Line_4) \/
        (p = Point_2 /\ l = Line_5) \/
        (p = Point_3 /\ l = Line_1) \/
        (p = Point_3 /\ l = Line_6) \/
        (p = Point_3 /\ l = Line_7) \/
        (p = Point_4 /\ l = Line_2) \/
        (p = Point_4 /\ l = Line_4) \/
        (p = Point_4 /\ l = Line_6) \/
        (p = Point_5 /\ l = Line_2) \/
        (p = Point_5 /\ l = Line_5) \/
        (p = Point_5 /\ l = Line_7) \/
        (p = Point_6 /\ l = Line_3) \/
        (p = Point_6 /\ l = Line_4) \/
        (p = Point_6 /\ l = Line_7) \/
        (p = Point_7 /\ l = Line_3) \/
        (p = Point_7 /\ l = Line_5) \/
        (p = Point_7 /\ l = Line_6)`;;

(* ------------------------------------------------------------------------- *)
(* Also produce a more convenient case-by-case rewrite.                      *)
(* ------------------------------------------------------------------------- *)

let ON_CLAUSES = Miz3_inline.prove
 (`(Point_1 ON Line_1 <=> T) /\
   (Point_1 ON Line_2 <=> T) /\
   (Point_1 ON Line_3 <=> T) /\
   (Point_1 ON Line_4 <=> F) /\
   (Point_1 ON Line_5 <=> F) /\
   (Point_1 ON Line_6 <=> F) /\
   (Point_1 ON Line_7 <=> F) /\
   (Point_2 ON Line_1 <=> T) /\
   (Point_2 ON Line_2 <=> F) /\
   (Point_2 ON Line_3 <=> F) /\
   (Point_2 ON Line_4 <=> T) /\
   (Point_2 ON Line_5 <=> T) /\
   (Point_2 ON Line_6 <=> F) /\
   (Point_2 ON Line_7 <=> F) /\
   (Point_3 ON Line_1 <=> T) /\
   (Point_3 ON Line_2 <=> F) /\
   (Point_3 ON Line_3 <=> F) /\
   (Point_3 ON Line_4 <=> F) /\
   (Point_3 ON Line_5 <=> F) /\
   (Point_3 ON Line_6 <=> T) /\
   (Point_3 ON Line_7 <=> T) /\
   (Point_4 ON Line_1 <=> F) /\
   (Point_4 ON Line_2 <=> T) /\
   (Point_4 ON Line_3 <=> F) /\
   (Point_4 ON Line_4 <=> T) /\
   (Point_4 ON Line_5 <=> F) /\
   (Point_4 ON Line_6 <=> T) /\
   (Point_4 ON Line_7 <=> F) /\
   (Point_5 ON Line_1 <=> F) /\
   (Point_5 ON Line_2 <=> T) /\
   (Point_5 ON Line_3 <=> F) /\
   (Point_5 ON Line_4 <=> F) /\
   (Point_5 ON Line_5 <=> T) /\
   (Point_5 ON Line_6 <=> F) /\
   (Point_5 ON Line_7 <=> T) /\
   (Point_6 ON Line_1 <=> F) /\
   (Point_6 ON Line_2 <=> F) /\
   (Point_6 ON Line_3 <=> T) /\
   (Point_6 ON Line_4 <=> T) /\
   (Point_6 ON Line_5 <=> F) /\
   (Point_6 ON Line_6 <=> F) /\
   (Point_6 ON Line_7 <=> T) /\
   (Point_7 ON Line_1 <=> F) /\
   (Point_7 ON Line_2 <=> F) /\
   (Point_7 ON Line_3 <=> T) /\
   (Point_7 ON Line_4 <=> F) /\
   (Point_7 ON Line_5 <=> T) /\
   (Point_7 ON Line_6 <=> T) /\
   (Point_7 ON Line_7 <=> F)`,
  ("@binding:Mizarlight/duality_holby.ml:72:4:ON_CLAUSES:0", {miz|((Point_1:Point) ON (Line_1:Line)) = (T:bool) /\
((Point_1:Point) ON (Line_2:Line)) = (T:bool) /\
((Point_1:Point) ON (Line_3:Line)) = (T:bool) /\
((Point_1:Point) ON (Line_4:Line)) = (F:bool) /\
((Point_1:Point) ON (Line_5:Line)) = (F:bool) /\
((Point_1:Point) ON (Line_6:Line)) = (F:bool) /\
((Point_1:Point) ON (Line_7:Line)) = (F:bool) /\
((Point_2:Point) ON (Line_1:Line)) = (T:bool) /\
((Point_2:Point) ON (Line_2:Line)) = (F:bool) /\
((Point_2:Point) ON (Line_3:Line)) = (F:bool) /\
((Point_2:Point) ON (Line_4:Line)) = (T:bool) /\
((Point_2:Point) ON (Line_5:Line)) = (T:bool) /\
((Point_2:Point) ON (Line_6:Line)) = (F:bool) /\
((Point_2:Point) ON (Line_7:Line)) = (F:bool) /\
((Point_3:Point) ON (Line_1:Line)) = (T:bool) /\
((Point_3:Point) ON (Line_2:Line)) = (F:bool) /\
((Point_3:Point) ON (Line_3:Line)) = (F:bool) /\
((Point_3:Point) ON (Line_4:Line)) = (F:bool) /\
((Point_3:Point) ON (Line_5:Line)) = (F:bool) /\
((Point_3:Point) ON (Line_6:Line)) = (T:bool) /\
((Point_3:Point) ON (Line_7:Line)) = (T:bool) /\
((Point_4:Point) ON (Line_1:Line)) = (F:bool) /\
((Point_4:Point) ON (Line_2:Line)) = (T:bool) /\
((Point_4:Point) ON (Line_3:Line)) = (F:bool) /\
((Point_4:Point) ON (Line_4:Line)) = (T:bool) /\
((Point_4:Point) ON (Line_5:Line)) = (F:bool) /\
((Point_4:Point) ON (Line_6:Line)) = (T:bool) /\
((Point_4:Point) ON (Line_7:Line)) = (F:bool) /\
((Point_5:Point) ON (Line_1:Line)) = (F:bool) /\
((Point_5:Point) ON (Line_2:Line)) = (T:bool) /\
((Point_5:Point) ON (Line_3:Line)) = (F:bool) /\
((Point_5:Point) ON (Line_4:Line)) = (F:bool) /\
((Point_5:Point) ON (Line_5:Line)) = (T:bool) /\
((Point_5:Point) ON (Line_6:Line)) = (F:bool) /\
((Point_5:Point) ON (Line_7:Line)) = (T:bool) /\
((Point_6:Point) ON (Line_1:Line)) = (F:bool) /\
((Point_6:Point) ON (Line_2:Line)) = (F:bool) /\
((Point_6:Point) ON (Line_3:Line)) = (T:bool) /\
((Point_6:Point) ON (Line_4:Line)) = (T:bool) /\
((Point_6:Point) ON (Line_5:Line)) = (F:bool) /\
((Point_6:Point) ON (Line_6:Line)) = (F:bool) /\
((Point_6:Point) ON (Line_7:Line)) = (T:bool) /\
((Point_7:Point) ON (Line_1:Line)) = (F:bool) /\
((Point_7:Point) ON (Line_2:Line)) = (F:bool) /\
((Point_7:Point) ON (Line_3:Line)) = (T:bool) /\
((Point_7:Point) ON (Line_4:Line)) = (F:bool) /\
((Point_7:Point) ON (Line_5:Line)) = (T:bool) /\
((Point_7:Point) ON (Line_6:Line)) = (T:bool) /\
((Point_7:Point) ON (Line_7:Line)) = (F:bool) [1] by REWRITE_TAC [ON; Line_DISTINCT; Point_DISTINCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Case analysis theorems.                                                   *)
(* ------------------------------------------------------------------------- *)

let FORALL_POINT = Miz3_inline.prove
 (`(!p. P p) <=> P Point_1 /\ P Point_2 /\ P Point_3 /\ P Point_4 /\
                 P Point_5 /\ P Point_6 /\ P Point_7`,
  ("@binding:Mizarlight/duality_holby.ml:128:4:FORALL_POINT:0", {miz|parameter P be Point->bool;
(!(p:Point). (P:Point->bool) (p:Point)) =
((P:Point->bool) (Point_1:Point) /\
 (P:Point->bool) (Point_2:Point) /\
 (P:Point->bool) (Point_3:Point) /\
 (P:Point->bool) (Point_4:Point) /\
 (P:Point->bool) (Point_5:Point) /\
 (P:Point->bool) (Point_6:Point) /\
 (P:Point->bool) (Point_7:Point)) [1]
proof
  (!(p:Point). (P:Point->bool) (p:Point))
  ==> (P:Point->bool) (Point_1:Point) /\
      (P:Point->bool) (Point_2:Point) /\
      (P:Point->bool) (Point_3:Point) /\
      (P:Point->bool) (Point_4:Point) /\
      (P:Point->bool) (Point_5:Point) /\
      (P:Point->bool) (Point_6:Point) /\
      (P:Point->bool) (Point_7:Point) [2] by SIMP_TAC [];
  (P:Point->bool) (Point_1:Point) /\
  (P:Point->bool) (Point_2:Point) /\
  (P:Point->bool) (Point_3:Point) /\
  (P:Point->bool) (Point_4:Point) /\
  (P:Point->bool) (Point_5:Point) /\
  (P:Point->bool) (Point_6:Point) /\
  (P:Point->bool) (Point_7:Point)
  ==> (!(p:Point). (P:Point->bool) (p:Point)) [3]
    by REWRITE_TAC [Point_INDUCT];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let EXISTS_POINT = Miz3_inline.prove
 (`(?p. P p) <=> P Point_1 \/ P Point_2 \/ P Point_3 \/ P Point_4 \/
                 P Point_5 \/ P Point_6 \/ P Point_7`,
  ("@binding:Mizarlight/duality_holby.ml:133:4:EXISTS_POINT:0", {miz|parameter P be Point->bool;
(?(p:Point). (P:Point->bool) (p:Point)) =
((P:Point->bool) (Point_1:Point) \/
 (P:Point->bool) (Point_2:Point) \/
 (P:Point->bool) (Point_3:Point) \/
 (P:Point->bool) (Point_4:Point) \/
 (P:Point->bool) (Point_5:Point) \/
 (P:Point->bool) (Point_6:Point) \/
 (P:Point->bool) (Point_7:Point)) [1]
proof
  ~(?(p:Point). (P:Point->bool) (p:Point)) =
  ~((P:Point->bool) (Point_1:Point) \/
    (P:Point->bool) (Point_2:Point) \/
    (P:Point->bool) (Point_3:Point) \/
    (P:Point->bool) (Point_4:Point) \/
    (P:Point->bool) (Point_5:Point) \/
    (P:Point->bool) (Point_6:Point) \/
    (P:Point->bool) (Point_7:Point)) [2]
    by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_POINT];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p <=> ~q) ==> (p <=> q)"))),2;
|miz}));;

let FORALL_LINE = Miz3_inline.prove
 (`(!p. P p) <=> P Line_1 /\ P Line_2 /\ P Line_3 /\ P Line_4 /\
                 P Line_5 /\ P Line_6 /\ P Line_7`,
  ("@binding:Mizarlight/duality_holby.ml:139:4:FORALL_LINE:0", {miz|parameter P be Line->bool;
(!(p:Line). (P:Line->bool) (p:Line)) =
((P:Line->bool) (Line_1:Line) /\
 (P:Line->bool) (Line_2:Line) /\
 (P:Line->bool) (Line_3:Line) /\
 (P:Line->bool) (Line_4:Line) /\
 (P:Line->bool) (Line_5:Line) /\
 (P:Line->bool) (Line_6:Line) /\
 (P:Line->bool) (Line_7:Line)) [1]
proof
  (!(p:Line). (P:Line->bool) (p:Line))
  ==> (P:Line->bool) (Line_1:Line) /\
      (P:Line->bool) (Line_2:Line) /\
      (P:Line->bool) (Line_3:Line) /\
      (P:Line->bool) (Line_4:Line) /\
      (P:Line->bool) (Line_5:Line) /\
      (P:Line->bool) (Line_6:Line) /\
      (P:Line->bool) (Line_7:Line) [2] by SIMP_TAC [];
  (P:Line->bool) (Line_1:Line) /\
  (P:Line->bool) (Line_2:Line) /\
  (P:Line->bool) (Line_3:Line) /\
  (P:Line->bool) (Line_4:Line) /\
  (P:Line->bool) (Line_5:Line) /\
  (P:Line->bool) (Line_6:Line) /\
  (P:Line->bool) (Line_7:Line)
  ==> (!(p:Line). (P:Line->bool) (p:Line)) [3]
    by REWRITE_TAC [Line_INDUCT];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let EXISTS_LINE = Miz3_inline.prove
 (`(?p. P p) <=> P Line_1 \/ P Line_2 \/ P Line_3 \/ P Line_4 \/
                 P Line_5 \/ P Line_6 \/ P Line_7`,
  ("@binding:Mizarlight/duality_holby.ml:144:4:EXISTS_LINE:0", {miz|parameter P be Line->bool;
(?(p:Line). (P:Line->bool) (p:Line)) =
((P:Line->bool) (Line_1:Line) \/
 (P:Line->bool) (Line_2:Line) \/
 (P:Line->bool) (Line_3:Line) \/
 (P:Line->bool) (Line_4:Line) \/
 (P:Line->bool) (Line_5:Line) \/
 (P:Line->bool) (Line_6:Line) \/
 (P:Line->bool) (Line_7:Line)) [1]
proof
  ~(?(p:Line). (P:Line->bool) (p:Line)) =
  ~((P:Line->bool) (Line_1:Line) \/
    (P:Line->bool) (Line_2:Line) \/
    (P:Line->bool) (Line_3:Line) \/
    (P:Line->bool) (Line_4:Line) \/
    (P:Line->bool) (Line_5:Line) \/
    (P:Line->bool) (Line_6:Line) \/
    (P:Line->bool) (Line_7:Line)) [2]
    by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_LINE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p <=> ~q) ==> (p <=> q)"))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence prove the axioms by a naive case split (a bit slow but easy).       *)
(* ------------------------------------------------------------------------- *)

let FANO_TAC =
  GEN_REWRITE_TAC DEPTH_CONV
   [FORALL_POINT; EXISTS_LINE; EXISTS_POINT; FORALL_LINE] THEN
  GEN_REWRITE_TAC DEPTH_CONV
   (basic_rewrites() @ [ON_CLAUSES; Point_DISTINCT; Line_DISTINCT]);;

let AXIOM_1 = time Miz3_inline.prove
 (`!p p'. ~(p = p') ==> ?l. p ON l /\ p' ON l /\
     !l'. p ON l' /\ p' ON l' ==> (l' = l)`,
  ("@binding:Mizarlight/duality_holby.ml:160:4:AXIOM_1:0", {miz|!(p:Point) (p':Point).
    ~((p:Point) = (p':Point))
    ==> (?(l:Line).
             (p:Point) ON (l:Line) /\
             (p':Point) ON (l:Line) /\
             (!(l':Line).
                  (p:Point) ON (l':Line) /\ (p':Point) ON (l':Line)
                  ==> (l':Line) = (l:Line))) [1] by FANO_TAC;
|miz}));;

let AXIOM_2 = time Miz3_inline.prove
 (`!l l'. ?p. p ON l /\ p ON l'`,
  ("@binding:Mizarlight/duality_holby.ml:165:4:AXIOM_2:0", {miz|!(l:Line) (l':Line).
    ?(p:Point). (p:Point) ON (l:Line) /\ (p:Point) ON (l':Line) [1] by FANO_TAC;
|miz}));;

let AXIOM_3 = time Miz3_inline.prove
 (`?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    ~(?l. p ON l /\ p' ON l /\ p'' ON l)`,
  ("@binding:Mizarlight/duality_holby.ml:169:4:AXIOM_3:0", {miz|?(p:Point) (p':Point) (p'':Point).
    ~((p:Point) = (p':Point)) /\
    ~((p':Point) = (p'':Point)) /\
    ~((p:Point) = (p'':Point)) /\
    ~(?(l:Line).
          (p:Point) ON (l:Line) /\
          (p':Point) ON (l:Line) /\
          (p'':Point) ON (l:Line)) [1] by FANO_TAC;
|miz}));;

let AXIOM_4 = time Miz3_inline.prove
 (`!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    p ON l /\ p' ON l /\ p'' ON l`,
  ("@binding:Mizarlight/duality_holby.ml:174:4:AXIOM_4:0", {miz|!(l:Line).
    ?(p:Point) (p':Point) (p'':Point).
        ~((p:Point) = (p':Point)) /\
        ~((p':Point) = (p'':Point)) /\
        ~((p:Point) = (p'':Point)) /\
        (p:Point) ON (l:Line) /\
        (p':Point) ON (l:Line) /\
        (p'':Point) ON (l:Line) [1] by FANO_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the interesting bit.                                                  *)
(* ------------------------------------------------------------------------- *)

let AXIOM_1' = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:183:4:AXIOM_1':0" {miz|!(p:Point) (p':Point) (l:Line) (l':Line).
    ~((p:Point) = (p':Point)) /\
    (p:Point) ON (l:Line) /\
    (p':Point) ON (l:Line) /\
    (p:Point) ON (l':Line) /\
    (p':Point) ON (l':Line)
    ==> (l':Line) = (l:Line) [1] by exec_tactic "steps ([fix [\"p:Point\"; \"p':Point\"; \"l:Line\"; \"l':Line\"];\n  assume \"~(p = p') /\\\\ p ON l /\\\\ p' ON l /\\\\ p ON l' /\\\\ p' ON l'\" at 1;\n  consider [\"l1:Line\"] st \"p ON l1 /\\\\ p' ON l1 /\\\\\n    !l'. p ON l' /\\\\ p' ON l' ==> (l' = l1)\" from [1] by [AXIOM_1] at 2;\n  have \"l = l1\" from [1;2];\n  so have \"... = l'\" from [1;2];\n  qed])";
|miz});;

let LEMMA_1 = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:194:4:LEMMA_1:0" {miz|!(O:Point). ?(l:Line). (O:Point) ON (l:Line) [1] by exec_tactic "steps ([consider [\"p:Point\"; \"p':Point\"; \"p'':Point\"] st\n   \"~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n     ~(?l. p ON l /\\\\ p' ON l /\\\\ p'' ON l)\" by [AXIOM_3] at 1;\n  fix [\"O:Point\"];\n  have \"~(p = O) \\/ ~(p' = O)\" from [1];\n  so consider [\"P:Point\"] st \"~(P = O)\" at 2;\n  consider [\"l:Line\"] st \"O ON l /\\\\ P ON l /\\\\\n    !l'. O ON l' /\\\\ P ON l' ==> (l' = l)\" from [2] by [AXIOM_1] at 3;\n  thus \"?l. O ON l\" from [3]])";
|miz});;

let DUAL_1 = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:206:4:DUAL_1:0" {miz|!(l:Line) (l':Line).
    ~((l:Line) = (l':Line))
    ==> (?(p:Point).
             (p:Point) ON (l:Line) /\
             (p:Point) ON (l':Line) /\
             (!(p':Point).
                  (p':Point) ON (l:Line) /\ (p':Point) ON (l':Line)
                  ==> (p':Point) = (p:Point))) [1] by exec_tactic "steps ([otherwise consider [\"l:Line\"; \"l':Line\"] st\n   \"~(l = l') /\\\\ !p. p ON l /\\\\ p ON l'\n     ==> ?p'. p' ON l /\\\\ p' ON l' /\\\\ ~(p' = p)\" at 1;\n  consider [\"p:Point\"] st \"p ON l /\\\\ p ON l'\" by [AXIOM_2] at 2;\n  consider [\"p':Point\"] st \"p' ON l /\\\\ p' ON l' /\\\\ ~(p' = p)\" from [1;2] at 3;\n  hence contradiction from [1;2] by [AXIOM_1']])";
|miz});;

let DUAL_2 = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:216:4:DUAL_2:0" {miz|!(p:Point) (p':Point).
    ?(l:Line). (p:Point) ON (l:Line) /\ (p':Point) ON (l:Line) [1] by exec_tactic "steps ([fix [\"p:Point\"; \"p':Point\"];\n  have \"?l. p ON l\" by [LEMMA_1] at 1;\n  have \"(p = p') \\/\n    ?l. p ON l /\\\\ p' ON l /\\\\\n      !l'. p ON l' /\\\\ p' ON l' ==> (l' = l)\" by [AXIOM_1];\n  hence thesis from [1]])";
|miz});;

let DUAL_3 = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:225:4:DUAL_3:0" {miz|?(l1:Line) (l2:Line) (l3:Line).
    ~((l1:Line) = (l2:Line)) /\
    ~((l2:Line) = (l3:Line)) /\
    ~((l1:Line) = (l3:Line)) /\
    ~(?(p:Point).
          (p:Point) ON (l1:Line) /\
          (p:Point) ON (l2:Line) /\
          (p:Point) ON (l3:Line)) [1] by exec_tactic "steps ([consider [\"p1:Point\"; \"p2:Point\"; \"p3:Point\"] st\n   \"~(p1 = p2) /\\\\ ~(p2 = p3) /\\\\ ~(p1 = p3) /\\\\\n      ~(?l. p1 ON l /\\\\ p2 ON l /\\\\ p3 ON l)\" by [AXIOM_3] at 1;\n  consider [\"l1:Line\"] st \"p1 ON l1 /\\\\ p3 ON l1\" by [DUAL_2] at 2;\n  consider [\"l2:Line\"] st \"p2 ON l2 /\\\\ p3 ON l2\" by [DUAL_2] at 3;\n  consider [\"l3:Line\"] st \"p1 ON l3 /\\\\ p2 ON l3\" by [DUAL_2] at 4;\n  take [\"l1\"; \"l2\"; \"l3\"];\n  thus \"~(l1 = l2) /\\\\ ~(l2 = l3) /\\\\ ~(l1 = l3)\" from [1;2;3;4] at 5;\n  otherwise consider [\"q:Point\"] st \"q ON l1 /\\\\ q ON l2 /\\\\ q ON l3\" at 6;\n  consider [\"q':Point\"] st \"q' ON l1 /\\\\ q' ON l3 /\\\\\n    !p'. p' ON l1 /\\\\ p' ON l3 ==> (p' = q')\" from [5] by [DUAL_1] at 7;\n  have \"q = q'\" from [6;7];\n  so have \"... = p1\" from [2;4;7];\n  hence contradiction from [1;3;6]])";
|miz});;

let DUAL_4 = (Miz3_inline.theorem "@binding:Mizarlight/duality_holby.ml:243:4:DUAL_4:0" {miz|!(O:Point).
    ?(OP:Line) (OQ:Line) (OR:Line).
        ~((OP:Line) = (OQ:Line)) /\
        ~((OQ:Line) = (OR:Line)) /\
        ~((OP:Line) = (OR:Line)) /\
        (O:Point) ON (OP:Line) /\
        (O:Point) ON (OQ:Line) /\
        (O:Point) ON (OR:Line) [1] by exec_tactic "steps ([fix [\"O:Point\"];\n  consider [\"OP:Line\"] st \"O ON OP\" by [LEMMA_1] at 1;\n  consider [\"p:Point\"; \"p':Point\"; \"p'':Point\"] st\n   \"~(p = p') /\\\\ ~(p' = p'') /\\\\ ~(p = p'') /\\\\\n      p ON OP /\\\\ p' ON OP /\\\\ p'' ON OP\" by [AXIOM_4] at 2;\n  have \"~(p = O) \\/ ~(p' = O)\" from [2];\n  so consider [\"P:Point\"] st \"~(P = O) /\\\\ P ON OP\" from [2] at 3;\n  consider [\"q:Point\"; \"q':Point\"; \"q'':Point\"] st\n   \"~(q = q') /\\\\ ~(q' = q'') /\\\\ ~(q = q'') /\\\\\n      ~(?l. q ON l /\\\\ q' ON l /\\\\ q'' ON l)\" by [AXIOM_3] at 4;\n  have \"~(q ON OP) \\/ ~(q' ON OP) \\/ ~(q'' ON OP)\" from [4];\n  so consider [\"Q:Point\"] st \"~(Q ON OP)\" at 5;\n  consider [\"l:Line\"] st \"P ON l /\\\\ Q ON l\" by [DUAL_2] at 6;\n  consider [\"r:Point\"; \"r':Point\"; \"r'':Point\"] st\n   \"~(r = r') /\\\\ ~(r' = r'') /\\\\ ~(r = r'') /\\\\\n      r ON l /\\\\ r' ON l /\\\\ r'' ON l\" by [AXIOM_4] at 7;\n  have \"((r = P) \\/ (r = Q) \\/ ~(r = P) /\\\\ ~(r = Q)) /\\\\\n    ((r' = P) \\/ (r' = Q) \\/ ~(r' = P) /\\\\ ~(r' = Q))\";\n  so consider [\"R:Point\"] st \"R ON l /\\\\ ~(R = P) /\\\\ ~(R = Q)\" from [7] at 8;\n  consider [\"OQ:Line\"] st \"O ON OQ /\\\\ Q ON OQ\" by [DUAL_2] at 9;\n  consider [\"OR:Line\"] st \"O ON OR /\\\\ R ON OR\" by [DUAL_2] at 10;\n  take [\"OP\"; \"OQ\"; \"OR\"];\n  have \"~(O ON l)\" from [1;3;5;6] by [AXIOM_1'];\n  hence \"~(OP = OQ) /\\\\ ~(OQ = OR) /\\\\ ~(OP = OR) /\\\\\n    O ON OP /\\\\ O ON OQ /\\\\ O ON OR\" from [1;3;5;6;8;9;10] by [AXIOM_1']])";
|miz});;

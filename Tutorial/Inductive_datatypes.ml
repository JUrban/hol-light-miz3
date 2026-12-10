let line_INDUCT,line_RECURSION = define_type
 "line = Line_1 | Line_2 | Line_3 | Line_4 |
         Line_5 | Line_6 | Line_7";;

let point_INDUCT,point_RECURSION = define_type
 "point = Point_1 | Point_2 | Point_3 | Point_4 |
          Point_5 | Point_6 | Point_7";;

let fano_incidence =
  [1,1; 1,2; 1,3; 2,1; 2,4; 2,5; 3,1; 3,6; 3,7; 4,2; 4,4;
   4,6; 5,2; 5,5; 5,7; 6,3; 6,4; 6,7; 7,3; 7,5; 7,6];;

let fano_point i = mk_const("Point_"^string_of_int i,[]);;
let fano_line i = mk_const("Line_"^string_of_int i,[]);;
let p = `p:point` and l = `l:line` ;;

let fano_clause (i,j) = mk_conj(mk_eq(p,fano_point i),mk_eq(l,fano_line j));;

parse_as_infix("ON",(11,"right"));;

let ON = new_definition
 (mk_eq(`((ON):point->line->bool) p l`,
        list_mk_disj(map fano_clause fano_incidence)));;

let ON_CLAUSES = Miz3_inline.prove_block
 (list_mk_conj(allpairs
    (fun i j -> mk_eq(mk_comb(mk_comb(`(ON)`,fano_point i),fano_line j),
                      if mem (i,j) fano_incidence then `T` else `F`))
    (1--7) (1--7)),
  ("@binding:Tutorial/Inductive_datatypes.ml:25:4:ON_CLAUSES:0", {miz|by REWRITE_TAC [ON; distinctness "line"; distinctness "point"];
|miz}));;

let FORALL_POINT = Miz3_inline.prove_block
 (`(!p. P p) <=> P Point_1 /\ P Point_2 /\ P Point_3 /\ P Point_4 /\
                 P Point_5 /\ P Point_6 /\ P Point_7`,
  ("@binding:Tutorial/Inductive_datatypes.ml:32:4:FORALL_POINT:0", {miz|proof
  (forall p. P p)
  ==> P Point_1 /\
      P Point_2 /\
      P Point_3 /\
      P Point_4 /\
      P Point_5 /\
      P Point_6 /\
      P Point_7 [forward] by SIMP_TAC [];
  P Point_1 /\
  P Point_2 /\
  P Point_3 /\
  P Point_4 /\
  P Point_5 /\
  P Point_6 /\
  P Point_7
  ==> (forall p. P p) [backward] by REWRITE_TAC [point_INDUCT];
qed by EQ_TAC, forward, backward;
|miz}));;

let FORALL_LINE = Miz3_inline.prove_block
 (`(!p. P p) <=> P Line_1 /\ P Line_2 /\ P Line_3 /\ P Line_4 /\
                 P Line_5 /\ P Line_6 /\ P Line_7`,
  ("@binding:Tutorial/Inductive_datatypes.ml:37:4:FORALL_LINE:0", {miz|proof
  (forall p. P p)
  ==> P Line_1 /\
      P Line_2 /\
      P Line_3 /\
      P Line_4 /\
      P Line_5 /\
      P Line_6 /\
      P Line_7 [forward] by SIMP_TAC [];
  P Line_1 /\
  P Line_2 /\
  P Line_3 /\
  P Line_4 /\
  P Line_5 /\
  P Line_6 /\
  P Line_7
  ==> (forall p. P p) [backward] by REWRITE_TAC [line_INDUCT];
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_POINT = Miz3_inline.prove_block
 (`(?p. P p) <=> P Point_1 \/ P Point_2 \/ P Point_3 \/ P Point_4 \/
                 P Point_5 \/ P Point_6 \/ P Point_7`,
  ("@binding:Tutorial/Inductive_datatypes.ml:42:4:EXISTS_POINT:0", {miz|proof
  ~(exists p. P p) <=>
  ~(P Point_1 \/
    P Point_2 \/
    P Point_3 \/
    P Point_4 \/
    P Point_5 \/
    P Point_6 \/
    P Point_7) [sufficient] by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_POINT];
qed by MATCH_MP_TAC (TAUT `(~p <=> ~q) ==> (p <=> q)`), sufficient;
|miz}));;

let EXISTS_LINE = Miz3_inline.prove_block
 (`(?p. P p) <=> P Line_1 \/ P Line_2 \/ P Line_3 \/ P Line_4 \/
                 P Line_5 \/ P Line_6 \/ P Line_7`,
  ("@binding:Tutorial/Inductive_datatypes.ml:48:4:EXISTS_LINE:0", {miz|proof
  ~(exists p. P p) <=>
  ~(P Line_1 \/
    P Line_2 \/
    P Line_3 \/
    P Line_4 \/
    P Line_5 \/
    P Line_6 \/
    P Line_7) [sufficient] by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_LINE];
qed by MATCH_MP_TAC (TAUT `(~p <=> ~q) ==> (p <=> q)`), sufficient;
|miz}));;

let FANO_TAC =
  GEN_REWRITE_TAC DEPTH_CONV
   [FORALL_POINT; EXISTS_LINE; EXISTS_POINT; FORALL_LINE] THEN
  GEN_REWRITE_TAC DEPTH_CONV
   (basic_rewrites() @
    [ON_CLAUSES; distinctness "point"; distinctness "line"]);;

let FANO_RULE tm = prove(tm,FANO_TAC);;

let AXIOM_1 = (Miz3_inline.theorem "@binding:Tutorial/Inductive_datatypes.ml:63:4:AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         p ON l /\
         p' ON l /\
         (forall l'. p ON l' /\ p' ON l' ==> l' = l))) by FANO_RULE;
|miz});;

let AXIOM_2 = (Miz3_inline.theorem "@binding:Tutorial/Inductive_datatypes.ml:67:4:AXIOM_2:0" {miz|forall l l'. exists p. p ON l /\ p ON l' by FANO_RULE;
|miz});;

let AXIOM_3 = (Miz3_inline.theorem "@binding:Tutorial/Inductive_datatypes.ml:70:4:AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p ON l /\ p' ON l /\ p'' ON l) by FANO_RULE;
|miz});;

let AXIOM_4 = (Miz3_inline.theorem "@binding:Tutorial/Inductive_datatypes.ml:74:4:AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    p ON l /\
    p' ON l /\
    p'' ON l) by FANO_RULE;
|miz});;

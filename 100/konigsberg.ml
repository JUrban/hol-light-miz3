(* ========================================================================= *)
(* Impossibility of Eulerian path for bridges of Koenigsberg.                *)
(* ========================================================================= *)

let edges = new_definition
  `edges(E:E->bool,V:V->bool,Ter:E->V->bool) = E`;;

let vertices = new_definition
  `vertices(E:E->bool,V:V->bool,Ter:E->V->bool) = V`;;

let termini = new_definition
  `termini(E:E->bool,V:V->bool,Ter:E->V->bool) = Ter`;;

(* ------------------------------------------------------------------------- *)
(* Definition of an undirected graph.                                        *)
(* ------------------------------------------------------------------------- *)

let graph = new_definition
 `graph G <=>
        !e. e IN edges(G)
            ==> ?a b. a IN vertices(G) /\ b IN vertices(G) /\
                      termini G e = {a,b}`;;

let TERMINI_IN_VERTICES = Miz3_inline.prove
 (`!G e v. graph G /\ e IN edges(G) /\ v IN termini G e ==> v IN vertices G`,
  ("@binding:100/konigsberg.ml:24:4:TERMINI_IN_VERTICES:0", {miz|!(G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) e v. (graph G /\ e IN edges G /\ v IN termini G e ==> v IN vertices G) by (REWRITE_TAC [graph; EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Connection in a graph.                                                    *)
(* ------------------------------------------------------------------------- *)

let connects = new_definition
 `connects G e (a,b) <=> termini G e = {a,b}`;;

(* ------------------------------------------------------------------------- *)
(* Delete an edge in a graph.                                                *)
(* ------------------------------------------------------------------------- *)

let delete_edge = new_definition
 `delete_edge e (E,V,Ter) = (E DELETE e,V,Ter)`;;

let DELETE_EDGE_CLAUSES = Miz3_inline.prove
 (`(!G. edges(delete_edge e G) = (edges G) DELETE e) /\
   (!G. vertices(delete_edge e G) = vertices G) /\
   (!G. termini(delete_edge e G) = termini G)`,
  ("@binding:100/konigsberg.ml:43:4:DELETE_EDGE_CLAUSES:0", {miz|parameter e be ?143175;
(!(G :(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)).
 edges (delete_edge e G) = edges G DELETE e) /\
(!(G :(?143175->bool)#(?143158->bool)#(?143175->?143158->bool)).
 vertices (delete_edge e G) = vertices G) /\
(!(G :(?143175->bool)#(?143176->bool)#(?143175->?143176->bool)).
 termini (delete_edge e G) = termini G) by REWRITE_TAC [FORALL_PAIR_THM; delete_edge; edges; vertices; termini];
|miz}));;

let GRAPH_DELETE_EDGE = Miz3_inline.prove
 (`!G e. graph G ==> graph(delete_edge e G)`,
  ("@binding:100/konigsberg.ml:49:4:GRAPH_DELETE_EDGE:0", {miz|!(G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) e. (graph G ==> graph (delete_edge e G)) by (REWRITE_TAC [graph; DELETE_EDGE_CLAUSES; IN_DELETE] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Local finiteness: set of edges with given endpoint is finite.             *)
(* ------------------------------------------------------------------------- *)

let locally_finite = new_definition
 `locally_finite G <=>
     !v. v IN vertices(G) ==> FINITE {e | e IN edges G /\ v IN termini G e}`;;

(* ------------------------------------------------------------------------- *)
(* Degree of a vertex.                                                       *)
(* ------------------------------------------------------------------------- *)

let localdegree = new_definition
 `localdegree G v e =
        if termini G e = {v} then 2
        else if v IN termini G e then 1
        else 0`;;

let degree = new_definition
 `degree G v = nsum {e | e IN edges G /\ v IN termini G e} (localdegree G v)`;;

let DEGREE_DELETE_EDGE = Miz3_inline.prove
 (`!G e:E v:V.
        graph G /\ locally_finite G /\ e IN edges(G)
        ==> degree G v =
                if termini G e = {v} then degree (delete_edge e G) v + 2
                else if v IN termini G e then degree (delete_edge e G) v + 1
                else degree (delete_edge e G) v`,
  ("@binding:100/konigsberg.ml:74:4:DEGREE_DELETE_EDGE:0", {miz|(!(G :(E->bool)#(V->bool)#(E->V->bool)).
 !e v.
     graph G /\ locally_finite G /\ e IN edges G
     ==> degree G v =
         (if termini G e = {v}
          then degree (delete_edge e G) v + 2
          else if v IN termini G e
               then degree (delete_edge e G) v + 1
               else degree (delete_edge e G) v)) [1]
proof
  !e (G :(E->bool)#(V->bool)#(E->V->bool)) v.
      e IN edges (G :(E->bool)#(V->bool)#(E->V->bool))
      ==> locally_finite (G :(E->bool)#(V->bool)#(E->V->bool))
      ==> graph (G :(E->bool)#(V->bool)#(E->V->bool))
      ==> degree (G :(E->bool)#(V->bool)#(E->V->bool)) v =
          (if termini (G :(E->bool)#(V->bool)#(E->V->bool)) e = {v}
           then degree
                (delete_edge e (G :(E->bool)#(V->bool)#(E->V->bool)))
                v +
                2
           else if v IN termini (G :(E->bool)#(V->bool)#(E->V->bool)) e
                then degree
                     (delete_edge e
                     (G :(E->bool)#(V->bool)#(E->V->bool)))
                     v +
                     1
                else degree
                     (delete_edge e
                     (G :(E->bool)#(V->bool)#(E->V->bool)))
                     v) [2]
  proof
    let e be E;
    let G be (E->bool)#(V->bool)#(E->V->bool);
    let v be V;
    assume e IN edges G [3];
    assume locally_finite G [4];
    assume graph G [5];
    !x.
    (x IN {e | e IN edges G /\ v IN termini G e}) =
    (x IN
    (if v IN termini G e
     then e INSERT {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     else {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'})) [6]
    proof
      let x be E;
      v IN termini G e
      ==> (x IN {e | e IN edges G /\ v IN termini G e}) =
          (x IN
           e INSERT
           {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}) [7]
      proof
        assume v IN termini G e [8];
        (x IN edges G /\ v IN termini G x) =
        (x = e \/ (x IN edges G /\ ~(x = e)) /\ v IN termini G x) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),5,4,3,8,9;
      ~(v IN termini G e)
      ==> (x IN {e | e IN edges G /\ v IN termini G e}) =
          (x IN
           {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}) [10]
      proof
        assume ~(v IN termini G e) [11];
        (x IN edges G /\ v IN termini G x) =
        ((x IN edges G /\ ~(x = e)) /\ v IN termini G x) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),5,4,3,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,10;
    {e | e IN edges G /\ v IN termini G e} =
    (if v IN termini G e
     then e INSERT {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     else {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION]),5,4,3,6;
    v IN termini G e
    ==> nsum
    (if v IN termini G e
     then e INSERT {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     else {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'})
    (localdegree G v) =
    (if termini G e = {v}
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
    (localdegree (delete_edge e G) v) +
    2
     else if v IN termini G e
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
         (localdegree (delete_edge e G) v) +
         1
     else nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
         (localdegree (delete_edge e G) v)) [14]
    proof
      assume v IN termini G e [15];
      FINITE {e | e IN edges G /\ v IN termini G e} [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [locally_finite; TERMINI_IN_VERTICES]),5,4,3,15;
      FINITE {e | e IN edges G /\ v IN termini G e} /\
      {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'} SUBSET
      {e | e IN edges G /\ v IN termini G e} [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; SUBSET]),5,4,3,15,16;
      ?t.
          FINITE t /\
          {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'} SUBSET
          t [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{e:E | e IN edges G /\\ (v:V) IN termini G e}")),5,4,3,15,17;
      FINITE {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'} [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,15,18;
      !x.
          x IN {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          ==> localdegree (delete_edge e G) v x = localdegree G v x [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [localdegree; DELETE_EDGE_CLAUSES]),5,4,3,15;
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree (delete_edge e G) v) =
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree G v) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),5,4,3,15,20;
      termini G e = {v}
      ==> 2 +
          nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree G v) =
          (if T
           then nsum
                {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
                (localdegree G v) +
                2
           else nsum
                {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
                (localdegree G v) +
                1) [22]
      proof
        assume termini G e = {v} [23];
        2 +
        nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
        (localdegree G v) =
        nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
        (localdegree G v) +
        2 [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,15,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,23,24;
      ~(termini G e = {v})
      ==> 1 +
          nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree G v) =
          (if F
           then nsum
                {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
                (localdegree G v) +
                2
           else nsum
                {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
                (localdegree G v) +
                1) [25]
      proof
        assume ~(termini G e = {v}) [26];
        1 +
        nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
        (localdegree G v) =
        nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
        (localdegree G v) +
        1 [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,15,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,26,27;
      (if termini G e = {v} then 2 else 1) +
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree G v) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree G v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree G v) +
            1) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,15,22,25;
      (if termini G e = {v} then 2 else 1) +
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree G v) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            1) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "nsum {e':E | (e' IN edges G /\\ ~(e' = e)) /\\ (v:V) IN termini G e'}\n         (localdegree (delete_edge e G) v) =\n    nsum {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}\n         (localdegree G v)")
  SUBST1_TAC),5,4,3,15,21,28;
      localdegree G v e +
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree G v) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            1) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [localdegree]),5,4,3,15,29;
      (if e IN {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree G v)
       else localdegree G v e +
            nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree G v)) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            1) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,15,30;
      nsum
      (e INSERT
       {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'})
      (localdegree G v) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            1) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE {e':E | (e' IN edges G /\\ ~(e' = e)) /\\ (v:V) IN termini G e'}")
  (fun th -> SIMP_TAC [NSUM_CLAUSES; th])),5,4,3,15,19,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,32;
    ~(v IN termini G e)
    ==> nsum
    (if v IN termini G e
     then e INSERT {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     else {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'})
    (localdegree G v) =
    (if termini G e = {v}
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
    (localdegree (delete_edge e G) v) +
    2
     else if v IN termini G e
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
         (localdegree (delete_edge e G) v) +
         1
     else nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
         (localdegree (delete_edge e G) v)) [33]
    proof
      assume ~(v IN termini G e) [34];
      termini G e = {v}
      ==> nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree G v) =
          nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree (delete_edge e G) v) +
          2 [35]
      proof
        assume termini G e = {v} [36];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_SING; EXTENSION]),5,4,3,34,36;
      ~(termini G e = {v})
      ==> nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree G v) =
          nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
          (localdegree (delete_edge e G) v) [37]
      proof
        assume ~(termini G e = {v}) [38];
        !x.
            (x IN edges G /\ ~(x = e)) /\ v IN termini G x
            ==> (if termini G x = {v}
                 then 2
                 else if v IN termini G x then 1 else 0) =
                (if termini (delete_edge e G) x = {v}
                 then 2
                 else if v IN termini (delete_edge e G) x then 1 else 0) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [DELETE_EDGE_CLAUSES]),5,4,3,34,38;
        !x.
            x IN
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            ==> localdegree G v x = localdegree (delete_edge e G) v x [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; localdegree]),5,4,3,34,38,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),5,4,3,34,38,40;
      nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
      (localdegree G v) =
      (if termini G e = {v}
       then nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v) +
            2
       else nsum
            {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
            (localdegree (delete_edge e G) v)) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,34,35,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,34,41;
    nsum
    (if v IN termini G e
     then e INSERT {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     else {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'})
    (localdegree G v) =
    (if termini G e = {v}
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
    (localdegree (delete_edge e G) v) +
    2
     else if v IN termini G e
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     (localdegree (delete_edge e G) v) +
     1
     else nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     (localdegree (delete_edge e G) v)) [42]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(v:V) IN termini G (e:E)")),5,4,3,14,33;
    nsum {e | e IN edges G /\ v IN termini G e} (localdegree G v) =
    (if termini G e = {v}
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
    (localdegree (delete_edge e G) v) +
    2
     else if v IN termini G e
     then nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     (localdegree (delete_edge e G) v) +
     1
     else nsum {e' | (e' IN edges G /\ ~(e' = e)) /\ v IN termini G e'}
     (localdegree (delete_edge e G) v)) [43] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{e:E | e IN edges G /\\ (v:V) IN termini G e} =\n        if v IN termini G e\n        then e INSERT {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}\n        else {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}")
  SUBST1_TAC),5,4,3,13,42;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [degree; DELETE_EDGE_CLAUSES; IN_DELETE]),5,4,3,43;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of Eulerian path.                                              *)
(* ------------------------------------------------------------------------- *)

let eulerian_RULES,eulerian_INDUCT,eulerian_CASES = new_inductive_definition
 `(!G a. a IN vertices G /\ edges G = {} ==> eulerian G [] (a,a)) /\
  (!G a b c e es. e IN edges(G) /\ connects G e (a,b) /\
                  eulerian (delete_edge e G) es (b,c)
                  ==> eulerian G (CONS e es) (a,c))`;;

let EULERIAN_FINITE = Miz3_inline.prove
 (`!G es ab. eulerian G es ab ==> FINITE (edges G)`,
  ("@binding:100/konigsberg.ml:127:4:EULERIAN_FINITE:0", {miz|!(G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) es ab. (eulerian G es ab ==> FINITE (edges G))
proof
  (forall G (a :?143808).
       (a :?143808) IN vertices G /\ edges G = ({} :?143807->bool)
       ==> FINITE (edges G)) /\
  (forall G (a :?143808) b (c :?143808) (e :?143807) (es :(?143807)list).
       (e :?143807) IN edges G /\
       connects G (e :?143807) ((a :?143808),b) /\
       FINITE (edges (delete_edge (e :?143807) G))
       ==> FINITE (edges G)) [sufficient] by SIMP_TAC [DELETE_EDGE_CLAUSES; FINITE_DELETE; FINITE_RULES];
qed by MATCH_MP_TAC eulerian_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let EULERIAN_ODD_LEMMA = Miz3_inline.prove
 (`!G:(E->bool)#(V->bool)#(E->V->bool) es ab.
        eulerian G es ab
        ==> graph G
            ==> FINITE(edges G) /\
                !v. v IN vertices G
                    ==> (ODD(degree G v) <=>
                         ~(FST ab = SND ab) /\ (v = FST ab \/ v = SND ab))`,
  ("@binding:100/konigsberg.ml:136:4:EULERIAN_ODD_LEMMA:0", {miz|(!(G :(E->bool)#(V->bool)#(E->V->bool)).
 !es ab.
     eulerian G es ab
     ==> graph G
     ==> FINITE (edges G) /\
         (!v.
              v IN vertices G
              ==> ODD (degree G v) =
                  (~(FST ab = SND ab) /\ (v = FST ab \/ v = SND ab)))) [1]
proof
  !G (a :V).
      (a :V) IN vertices G /\ edges G = ({} :E->bool)
      ==> graph G
      ==> FINITE ({} :E->bool) /\
          (!v.
               v IN vertices G
               ==> ~ODD (nsum ({} :E->bool) (localdegree G v))) [2]
    by SIMP_TAC [NSUM_CLAUSES; FINITE_RULES; ARITH];
  (!(G :(E->bool)#(V->bool)#(E->V->bool)).
   !a.
       a IN vertices G /\ edges G = {}
       ==> graph G
       ==> FINITE (edges G) /\
           (!v.
                v IN vertices G
                ==> ODD (degree G v) =
                    (~(FST (a,a) = SND (a,a)) /\
                     (v = FST (a,a) \/ v = SND (a,a))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [degree; NOT_IN_EMPTY; SET_RULE (parse_term "{x | F} = {}")]),2;
  !e b a c (G :(E->bool)#(V->bool)#(E->V->bool)).
      e IN edges (G :(E->bool)#(V->bool)#(E->V->bool)) /\
      connects (G :(E->bool)#(V->bool)#(E->V->bool)) e (a,b) /\
      (graph (delete_edge e (G :(E->bool)#(V->bool)#(E->V->bool)))
       ==> FINITE (edges (G :(E->bool)#(V->bool)#(E->V->bool))) /\
           (!v.
                v IN vertices (G :(E->bool)#(V->bool)#(E->V->bool))
                ==> ODD
                    (degree
                     (delete_edge e
                     (G :(E->bool)#(V->bool)#(E->V->bool)))
                    v) =
                    (~(b = c) /\ (v = b \/ v = c))))
      ==> graph (G :(E->bool)#(V->bool)#(E->V->bool))
      ==> (!v.
               v IN vertices (G :(E->bool)#(V->bool)#(E->V->bool))
               ==> ODD (degree (G :(E->bool)#(V->bool)#(E->V->bool)) v) =
                   (~(a = c) /\ (v = a \/ v = c))) [4]
  proof
    let e be E;
    let b a c be V;
    let G be (E->bool)#(V->bool)#(E->V->bool);
    graph G
    ==> e IN edges G /\
    connects G e (a,b) /\
    (graph (delete_edge e G)
    ==> FINITE (edges G) /\
    (!v.
        v IN vertices G
        ==> ODD (degree (delete_edge e G) v) =
            (~(b = c) /\ (v = b \/ v = c))))
    ==> (!v.
    v IN vertices G
    ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c))) [5]
    proof
      assume graph G [6];
      (!v.
           v IN vertices G
           ==> ODD (degree (delete_edge e G) v) =
               (~(b = c) /\ (v = b \/ v = c)))
      ==> FINITE (edges G)
      ==> connects G e (a,b)
      ==> e IN edges G
      ==> (!v.
               v IN vertices G
               ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c))) [7]
      proof
        assume !v.
                   v IN vertices G
                   ==> ODD (degree (delete_edge e G) v) =
                       (~(b = c) /\ (v = b \/ v = c)) [8];
        assume FINITE (edges G) [9];
        assume connects G e (a,b) [10];
        assume e IN edges G [11];
        !v.
            v IN vertices G
            ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c)) [12]
        proof
          let v be V;
          v IN vertices G
          ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c)) [13]
          proof
            assume v IN vertices G [14];
            !v'.
                v' IN vertices G
                ==> FINITE {e | e IN edges G /\ v' IN termini G e} [15]
            proof
              let v' be V;
              v' IN vertices G
              ==> FINITE {e | e IN edges G /\ v' IN termini G e} [16]
              proof
                assume v' IN vertices G [17];
                FINITE (edges G) /\
                {e | e IN edges G /\ v' IN termini G e} SUBSET edges G [18]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),6,11,10,9,8,14,17;
                ?t.
                    FINITE t /\
                    {e | e IN edges G /\ v' IN termini G e} SUBSET t [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "edges(G:(E->bool)#(V->bool)#(E->V->bool))")),6,11,10,9,8,14,17,18;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,11,10,9,8,14,17,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,11,10,9,8,14,16;
            !v.
                v IN vertices G
                ==> FINITE {e | e IN edges G /\ v IN termini G e} [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,11,10,9,8,14,15;
            graph G /\ locally_finite G /\ e IN edges G [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [locally_finite]),6,11,10,9,8,14,20;
            b = a
            ==> (!v. v = a \/ v = b ==> v IN vertices G)
            ==> ODD
                (if {a, b} = {v}
                 then degree (delete_edge e G) v + 2
                 else if v = a \/ v = b
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [22]
            proof
              assume b = a [23];
              v = a
              ==> (!v. v = a ==> v IN vertices G)
              ==> ODD (degree (delete_edge e G) v + 2) =
                  (~(a = c) /\ (T \/ v = c)) [24]
              proof
                assume v = a [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,23,25;
              ~(v = a)
              ==> (!v. v = a ==> v IN vertices G)
              ==> ODD
                  (if F
                   then degree (delete_edge e G) v + 1
                   else degree (delete_edge e G) v) =
                  (~(a = c) /\ (F \/ v = c)) [26]
              proof
                assume ~(v = a) [27];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,23,27;
              (!v. v = a ==> v IN vertices G)
              ==> ODD
                  (if v = a
                   then degree (delete_edge e G) v + 2
                   else if v = a
                        then degree (delete_edge e G) v + 1
                        else degree (delete_edge e G) v) =
                  (~(a = c) /\ (v = a \/ v = c)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,11,9,8,14,23,24,26;
              (!v. v = a ==> v IN vertices G)
              ==> ODD
                  (if {a, a} = {v}
                   then degree (delete_edge e G) v + 2
                   else if v = a
                        then degree (delete_edge e G) v + 1
                        else degree (delete_edge e G) v) =
                  (~(a = c) /\ (v = a \/ v = c)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{a,a} = {v} <=> v = a")]),6,11,9,8,14,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,11,9,8,14,23,29;
            ~(b = a)
            ==> (!v. v = a \/ v = b ==> v IN vertices G)
            ==> ODD
                (if {a, b} = {v}
                 then degree (delete_edge e G) v + 2
                 else if v = a \/ v = b
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [30]
            proof
              assume ~(b = a) [31];
              v = a \/ v = b
              ==> (!v. v = a \/ v = b ==> v IN vertices G)
              ==> ODD (degree (delete_edge e G) v + 1) =
                  (~(a = c) /\ (v = a \/ v = c)) [32]
              proof
                assume v = a \/ v = b [33];
                (!v. v = a \/ v = b ==> v IN vertices G)
                ==> ~(~(b = c) /\ (v = b \/ v = c)) =
                    (~(a = c) /\ (v = a \/ v = c)) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,11,9,8,14,31,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,31,33,34;
              ~(v = a \/ v = b)
              ==> (!v. v = a \/ v = b ==> v IN vertices G)
              ==> ODD (degree (delete_edge e G) v) =
                  (~(a = c) /\ (v = a \/ v = c)) [35]
              proof
                assume ~(v = a \/ v = b) [36];
                (!v. v = a \/ v = b ==> v IN vertices G)
                ==> (~(b = c) /\ (v = b \/ v = c)) =
                    (~(a = c) /\ (v = a \/ v = c)) [37]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,11,9,8,14,31,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,31,36,37;
              (!v. v = a \/ v = b ==> v IN vertices G)
              ==> ODD
                  (if v = a \/ v = b
                   then degree (delete_edge e G) v + 1
                   else degree (delete_edge e G) v) =
                  (~(a = c) /\ (v = a \/ v = c)) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,11,9,8,14,31,32,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SET_RULE (parse_term "{a,b} = {v} <=> a = b /\\ a = v")]),6,11,9,8,14,31,38;
            (!v. v = a \/ v = b ==> v IN vertices G)
            ==> ODD
                (if {a, b} = {v}
                 then degree (delete_edge e G) v + 2
                 else if v = a \/ v = b
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b:V = a")),6,11,9,8,14,22,30;
            (!v. v IN {a, b} ==> v IN vertices G)
            ==> ODD
                (if {a, b} = {v}
                 then degree (delete_edge e G) v + 2
                 else if v IN {a, b}
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),6,11,9,8,14,39;
            termini G e = {a, b}
            ==> (!v. v IN termini G e ==> v IN vertices G)
            ==> ODD
                (if termini G e = {v}
                 then degree (delete_edge e G) v + 2
                 else if v IN termini G e
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,11,9,8,14,40;
            (!v. v IN termini G e ==> v IN vertices G)
            ==> ODD
                (if termini G e = {v}
                 then degree (delete_edge e G) v + 2
                 else if v IN termini G e
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [connects]))),6,11,10,9,8,14,41;
            (!v.
                 graph G /\ e IN edges G /\ v IN termini G e
                 ==> v IN vertices G)
            ==> ODD
                (if termini G e = {v}
                 then degree (delete_edge e G) v + 2
                 else if v IN termini G e
                      then degree (delete_edge e G) v + 1
                      else degree (delete_edge e G) v) =
                (~(a = c) /\ (v = a \/ v = c)) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,11,10,9,8,14,42;
            ODD
            (if termini G e = {v}
             then degree (delete_edge e G) v + 2
             else if v IN termini G e
                  then degree (delete_edge e G) v + 1
                  else degree (delete_edge e G) v) =
            (~(a = c) /\ (v = a \/ v = c)) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "G:(E->bool)#(V->bool)#(E->V->bool)"; parse_term "e:E"]
     TERMINI_IN_VERTICES)),6,11,10,9,8,14,43;
            degree G v =
            (if termini G e = {v}
             then degree (delete_edge e G) v + 2
             else if v IN termini G e
                  then degree (delete_edge e G) v + 1
                  else degree (delete_edge e G) v)
            ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c)) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,11,10,9,8,14,44;
            (graph G /\ locally_finite G /\ e IN edges G
             ==> degree G v =
                 (if termini G e = {v}
                  then degree (delete_edge e G) v + 2
                  else if v IN termini G e
                       then degree (delete_edge e G) v + 1
                       else degree (delete_edge e G) v))
            ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,11,10,9,8,14,21,45;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "G:(E->bool)#(V->bool)#(E->V->bool)";
     parse_term "e:E";
     parse_term "v:V"] DEGREE_DELETE_EDGE)),6,11,10,9,8,14,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,11,10,9,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:V")),6,11,10,9,8,12;
      e IN edges G /\
      connects G e (a,b) /\
      FINITE (edges G) /\
      (!v.
           v IN vertices G
           ==> ODD (degree (delete_edge e G) v) =
               (~(b = c) /\ (v = b \/ v = c)))
      ==> (!v.
               v IN vertices G
               ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c))) [47]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GRAPH_DELETE_EDGE]),6,47;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),5;
  (!(G :(E->bool)#(V->bool)#(E->V->bool)).
   !a b c e.
       e IN edges G /\
       connects G e (a,b) /\
       (graph (delete_edge e G)
        ==> FINITE (edges G) /\
            (!v.
                 v IN vertices G
                 ==> ODD (degree (delete_edge e G) v) =
                     (~(b = c) /\ (v = b \/ v = c))))
       ==> graph G
       ==> (!v.
                v IN vertices G
                ==> ODD (degree G v) = (~(a = c) /\ (v = a \/ v = c)))) [48]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
  !G (a :V) b c (e :E) (es :(E)list).
      (e :E) IN edges G /\
      connects G (e :E) ((a :V),b) /\
      (graph (delete_edge (e :E) G)
       ==> FINITE (edges (delete_edge (e :E) G)) /\
           (!v.
                v IN vertices (delete_edge (e :E) G)
                ==> ODD (degree (delete_edge (e :E) G) v) =
                    (~(FST (b,c) = SND (b,c)) /\
                     (v = FST (b,c) \/ v = SND (b,c)))))
      ==> graph G
      ==> FINITE (edges G) /\
          (!v.
               v IN vertices G
               ==> ODD (degree G v) =
                   (~(FST ((a :V),c) = SND ((a :V),c)) /\
                    (v = FST ((a :V),c) \/ v = SND ((a :V),c)))) [49]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GRAPH_DELETE_EDGE; FINITE_DELETE; DELETE_EDGE_CLAUSES]),48;
  (!G (a :V).
       (a :V) IN vertices G /\ edges G = ({} :E->bool)
       ==> graph G
       ==> FINITE (edges G) /\
           (!v.
                v IN vertices G
                ==> ODD (degree G v) =
                    (~(FST ((a :V),(a :V)) = SND ((a :V),(a :V))) /\
                     (v = FST ((a :V),(a :V)) \/
                      v = SND ((a :V),(a :V)))))) /\
  (!G (a :V) b c (e :E) (es :(E)list).
       (e :E) IN edges G /\
       connects G (e :E) ((a :V),b) /\
       (graph (delete_edge (e :E) G)
        ==> FINITE (edges (delete_edge (e :E) G)) /\
            (!v.
                 v IN vertices (delete_edge (e :E) G)
                 ==> ODD (degree (delete_edge (e :E) G) v) =
                     (~(FST (b,c) = SND (b,c)) /\
                      (v = FST (b,c) \/ v = SND (b,c)))))
       ==> graph G
       ==> FINITE (edges G) /\
           (!v.
                v IN vertices G
                ==> ODD (degree G v) =
                    (~(FST ((a :V),c) = SND ((a :V),c)) /\
                     (v = FST ((a :V),c) \/ v = SND ((a :V),c))))) [50]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,49;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC eulerian_INDUCT),50;
|miz}));;

let EULERIAN_ODD = Miz3_inline.prove
 (`!G es a b.
        graph G /\ eulerian G es (a,b)
        ==> !v. v IN vertices G
                ==> (ODD(degree G v) <=> ~(a = b) /\ (v = a \/ v = b))`,
  ("@binding:100/konigsberg.ml:174:4:EULERIAN_ODD:0", {miz|!(G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) es a b. (graph G /\ eulerian G es (a,b)
==> (forall v.
         v IN vertices G
         ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))))
proof
  let G be (?143989->bool)#(?144030->bool)#(?143989->?144030->bool);
  let es be (?143989)list;
  let a b be ?144030;
  now [sufficient]
    assume graph G [hyp];
    thus eulerian G es (a,b)
    ==> (forall v.
             v IN vertices G
             ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b)))
    proof
      (graph G
       ==> FINITE (edges G) /\
           (forall v.
                v IN vertices G
                ==> (ODD (degree G v) <=>
                     ~(FST (a,b) = SND (a,b)) /\
                     (v = FST (a,b) \/ v = SND (a,b)))))
      ==> (forall v.
               v IN vertices G
               ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))) [sufficient2] by ASM_SIMP_TAC [FST; SND], hyp;
    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP EULERIAN_ODD_LEMMA)), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the actual Koenigsberg configuration.                                 *)
(* ------------------------------------------------------------------------- *)

let KOENIGSBERG = Miz3_inline.prove
 (`!G. vertices(G) = {0,1,2,3} /\
       edges(G) = {10,20,30,40,50,60,70} /\
       termini G (10) = {0,1} /\
       termini G (20) = {0,2} /\
       termini G (30) = {0,3} /\
       termini G (40) = {1,2} /\
       termini G (50) = {1,2} /\
       termini G (60) = {2,3} /\
       termini G (70) = {2,3}
       ==> ~(?es a b. eulerian G es (a,b))`,
  ("@binding:100/konigsberg.ml:187:4:KOENIGSBERG:0", {miz|!G. (vertices G = {0, 1, 2, 3} /\
edges G = {10, 20, 30, 40, 50, 60, 70} /\
termini G 10 = {0, 1} /\
termini G 20 = {0, 2} /\
termini G 30 = {0, 3} /\
termini G 40 = {1, 2} /\
termini G 50 = {1, 2} /\
termini G 60 = {2, 3} /\
termini G 70 = {2, 3}
==> ~(exists es a b. eulerian G es (a,b)))
proof
  let G be (num->bool)#(num->bool)#(num->num->bool);
  assume vertices G = {0, 1, 2, 3} /\
  edges G = {10, 20, 30, 40, 50, 60, 70} /\
  termini G 10 = {0, 1} /\
  termini G 20 = {0, 2} /\
  termini G 30 = {0, 3} /\
  termini G 40 = {1, 2} /\
  termini G 50 = {1, 2} /\
  termini G 60 = {2, 3} /\
  termini G 70 = {2, 3} [hyp];
  now [sufficient3]
    let es be (num)list;
    let a b be num;
    thus (graph G /\ eulerian G es (a,b)
     ==> (forall v.
              v IN vertices G
              ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))))
    ==> ~eulerian G es (a,b)
    proof
      now [sufficient4]
        assume eulerian G es (a,b) [hyp2];
        thus (graph G /\ eulerian G es (a,b)
         ==> (forall v.
                  v IN vertices G
                  ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))))
        ==> false
        proof
          graph G /\ eulerian G es (a,b) [first]
          proof
            forall e.
                e IN {10, 20, 30, 40, 50, 60, 70}
                ==> (exists a b.
                         a IN {0, 1, 2, 3} /\
                         b IN {0, 1, 2, 3} /\
                         termini G e = {a, b}) [sufficient5]
            proof
              let e be num;
              now [branch]
                assume e = 10 [hyp3];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp3;
              end;
              now [branch2]
                assume e = 20 [hyp4];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp4;
              end;
              now [branch3]
                assume e = 30 [hyp5];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp5;
              end;
              now [branch4]
                assume e = 40 [hyp6];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp6;
              end;
              now [branch5]
                assume e = 50 [hyp7];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp7;
              end;
              now [branch6]
                assume e = 60 [hyp8];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp8;
              end;
              now [branch7]
                assume e = 70 [hyp9];
                thus exists a b.
                    (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                    (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                    termini G e = {a, b} by (ASM_REWRITE_TAC
                  [SET_RULE
                     `{a,b} = {x,y} <=> a = x /\ b = y \/ a = y /\ b = x`] THEN MESON_TAC []), hyp, hyp2, hyp9;
              end;
              e = 10 \/ e = 20 \/ e = 30 \/ e = 40 \/ e = 50 \/ e = 60 \/ e = 70
              ==> (exists a b.
                       (a = 0 \/ a = 1 \/ a = 2 \/ a = 3) /\
                       (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) /\
                       termini G e = {a, b}) [sufficient6] by STRIP_TAC, hyp, hyp2, branch, branch2, branch3, branch4, branch5, branch6, branch7;
            qed by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient6;
          qed by ASM_REWRITE_TAC [graph], hyp, hyp2, sufficient5;
          (forall v.
               v IN vertices G
               ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b)))
          ==> false [second]
          proof
            (3 = 0
             ==> (ODD
                  ((if 0 = 1 then 2 else 1) +
                   (if 0 = 2 then 2 else 1) +
                   (if 0 = 3 then 2 else 1) +
                   0) <=>
                  ~(a = b) /\ (0 = a \/ 0 = b))) /\
            (3 = 1
             ==> (ODD
                  ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                   (if 1 = 2 then 2 else 1) +
                   (if 1 = 2 then 2 else 1) +
                   0) <=>
                  ~(a = b) /\ (1 = a \/ 1 = b))) /\
            (3 = 2
             ==> (ODD
                  ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                   (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                   (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                   (if 2 = 3 then 2 else 1) +
                   (if 2 = 3 then 2 else 1) +
                   0) <=>
                  ~(a = b) /\ (2 = a \/ 2 = b))) /\
            (3 = 3
             ==> (ODD
                  ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                   (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                   (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                   0) <=>
                  ~(a = b) /\ (3 = a \/ 3 = b)))
            ==> (2 = 0
                 ==> (ODD
                      ((if 0 = 1 then 2 else 1) +
                       (if 0 = 2 then 2 else 1) +
                       (if 0 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (0 = a \/ 0 = b))) /\
                (2 = 1
                 ==> (ODD
                      ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (1 = a \/ 1 = b))) /\
                (2 = 2
                 ==> (ODD
                      ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (2 = a \/ 2 = b))) /\
                (2 = 3
                 ==> (ODD
                      ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (3 = a \/ 3 = b)))
            ==> (1 = 0
                 ==> (ODD
                      ((if 0 = 1 then 2 else 1) +
                       (if 0 = 2 then 2 else 1) +
                       (if 0 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (0 = a \/ 0 = b))) /\
                (1 = 1
                 ==> (ODD
                      ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (1 = a \/ 1 = b))) /\
                (1 = 2
                 ==> (ODD
                      ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (2 = a \/ 2 = b))) /\
                (1 = 3
                 ==> (ODD
                      ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (3 = a \/ 3 = b)))
            ==> (0 = 0
                 ==> (ODD
                      ((if 0 = 1 then 2 else 1) +
                       (if 0 = 2 then 2 else 1) +
                       (if 0 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (0 = a \/ 0 = b))) /\
                (0 = 1
                 ==> (ODD
                      ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       (if 1 = 2 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (1 = a \/ 1 = b))) /\
                (0 = 2
                 ==> (ODD
                      ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       (if 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (2 = a \/ 2 = b))) /\
                (0 = 3
                 ==> (ODD
                      ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                       0) <=>
                      ~(a = b) /\ (3 = a \/ 3 = b)))
            ==> false [sufficient21] by (REWRITE_TAC [ARITH] THEN ARITH_TAC), hyp, hyp2;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        ((if 0 = 1 then 2 else 1) +
                         (if 0 = 2 then 2 else 1) +
                         (if 0 = 3 then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                         (if 1 = 2 then 2 else 1) +
                         (if 1 = 2 then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                         (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                         (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                         (if 2 = 3 then 2 else 1) +
                         (if 2 = 3 then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                         (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                         (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient20] by DISCH_THEN
              (fun th ->
                 then_
                   (then_
                      (then_ (MP_TAC (SPEC `0` th))
                         (MP_TAC (SPEC `1` th)))
                      (MP_TAC (SPEC `2` th)))
                   (MP_TAC (SPEC `3` th))), hyp, hyp2, sufficient21;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        ((if {0, 1} = {0} then 2 else 1) +
                         (if {0, 2} = {0} then 2 else 1) +
                         (if {0, 3} = {0} then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        ((if {0, 1} = {1} then 2 else 1) +
                         (if {1, 2} = {1} then 2 else 1) +
                         (if {1, 2} = {1} then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        ((if {0, 2} = {2} then 2 else 1) +
                         (if {1, 2} = {2} then 2 else 1) +
                         (if {1, 2} = {2} then 2 else 1) +
                         (if {2, 3} = {2} then 2 else 1) +
                         (if {2, 3} = {2} then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        ((if {0, 3} = {3} then 2 else 1) +
                         (if {2, 3} = {3} then 2 else 1) +
                         (if {2, 3} = {3} then 2 else 1) +
                         0) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient19] by REWRITE_TAC [SET_RULE `{a,b} = {x} <=> x = a /\ a = b`], sufficient20;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (localdegree G 0 10 +
                         localdegree G 0 20 +
                         localdegree G 0 30 +
                         0) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (localdegree G 1 10 +
                         localdegree G 1 40 +
                         localdegree G 1 50 +
                         0) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (localdegree G 2 20 +
                         localdegree G 2 40 +
                         localdegree G 2 50 +
                         localdegree G 2 60 +
                         localdegree G 2 70 +
                         0) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (localdegree G 3 30 +
                         localdegree G 3 60 +
                         localdegree G 3 70 +
                         0) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient18] by ASM_REWRITE_TAC [localdegree; IN_INSERT; NOT_IN_EMPTY; ARITH], hyp, hyp2, sufficient19;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (if 10 IN {20, 30}
                         then if 20 IN {30}
                              then if 30 IN {} then 0 else localdegree G 0 30 + 0
                              else localdegree G 0 20 +
                                   (if 30 IN {} then 0 else localdegree G 0 30 + 0)
                         else localdegree G 0 10 +
                              (if 20 IN {30}
                               then if 30 IN {} then 0 else localdegree G 0 30 + 0
                               else localdegree G 0 20 +
                                    (if 30 IN {} then 0 else localdegree G 0 30 + 0))) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (if 10 IN {40, 50}
                         then if 40 IN {50}
                              then if 50 IN {} then 0 else localdegree G 1 50 + 0
                              else localdegree G 1 40 +
                                   (if 50 IN {} then 0 else localdegree G 1 50 + 0)
                         else localdegree G 1 10 +
                              (if 40 IN {50}
                               then if 50 IN {} then 0 else localdegree G 1 50 + 0
                               else localdegree G 1 40 +
                                    (if 50 IN {} then 0 else localdegree G 1 50 + 0))) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (if 20 IN {40, 50, 60, 70}
                         then if 40 IN {50, 60, 70}
                              then if 50 IN {60, 70}
                                   then if 60 IN {70}
                                        then if 70 IN {}
                                             then 0
                                             else localdegree G 2 70 + 0
                                        else localdegree G 2 60 +
                                             (if 70 IN {}
                                              then 0
                                              else localdegree G 2 70 + 0)
                                   else localdegree G 2 50 +
                                        (if 60 IN {70}
                                         then if 70 IN {}
                                              then 0
                                              else localdegree G 2 70 + 0
                                         else localdegree G 2 60 +
                                              (if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0))
                              else localdegree G 2 40 +
                                   (if 50 IN {60, 70}
                                    then if 60 IN {70}
                                         then if 70 IN {}
                                              then 0
                                              else localdegree G 2 70 + 0
                                         else localdegree G 2 60 +
                                              (if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0)
                                    else localdegree G 2 50 +
                                         (if 60 IN {70}
                                          then if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0
                                          else localdegree G 2 60 +
                                               (if 70 IN {}
                                                then 0
                                                else localdegree G 2 70 + 0)))
                         else localdegree G 2 20 +
                              (if 40 IN {50, 60, 70}
                               then if 50 IN {60, 70}
                                    then if 60 IN {70}
                                         then if 70 IN {}
                                              then 0
                                              else localdegree G 2 70 + 0
                                         else localdegree G 2 60 +
                                              (if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0)
                                    else localdegree G 2 50 +
                                         (if 60 IN {70}
                                          then if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0
                                          else localdegree G 2 60 +
                                               (if 70 IN {}
                                                then 0
                                                else localdegree G 2 70 + 0))
                               else localdegree G 2 40 +
                                    (if 50 IN {60, 70}
                                     then if 60 IN {70}
                                          then if 70 IN {}
                                               then 0
                                               else localdegree G 2 70 + 0
                                          else localdegree G 2 60 +
                                               (if 70 IN {}
                                                then 0
                                                else localdegree G 2 70 + 0)
                                     else localdegree G 2 50 +
                                          (if 60 IN {70}
                                           then if 70 IN {}
                                                then 0
                                                else localdegree G 2 70 + 0
                                           else localdegree G 2 60 +
                                                (if 70 IN {}
                                                 then 0
                                                 else localdegree G 2 70 + 0))))) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (if 30 IN {60, 70}
                         then if 60 IN {70}
                              then if 70 IN {} then 0 else localdegree G 3 70 + 0
                              else localdegree G 3 60 +
                                   (if 70 IN {} then 0 else localdegree G 3 70 + 0)
                         else localdegree G 3 30 +
                              (if 60 IN {70}
                               then if 70 IN {} then 0 else localdegree G 3 70 + 0
                               else localdegree G 3 60 +
                                    (if 70 IN {} then 0 else localdegree G 3 70 + 0))) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient17] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH], sufficient18;
            ~(forall v.
                  (v = 0
                   ==> (ODD (nsum {10, 20, 30} (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD (nsum {10, 40, 50} (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD (nsum {20, 40, 50, 60, 70} (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD (nsum {30, 60, 70} (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient16] by SIMP_TAC [NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY], hyp, hyp2, sufficient17;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum (10 INSERT 20 INSERT {e | e = 30}) (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum (10 INSERT 40 INSERT {e | e = 50}) (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         (20 INSERT 40 INSERT 50 INSERT 60 INSERT {e | e = 70})
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum (30 INSERT 60 INSERT {e | e = 70}) (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient15] by REWRITE_TAC [SET_RULE `{x | x = a} = {a}`], sufficient16;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum {e | e = 10 \/ e = 20 \/ e = 30} (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum {e | e = 10 \/ e = 40 \/ e = 50} (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum {e | e = 20 \/ e = 40 \/ e = 50 \/ e = 60 \/ e = 70}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum {e | e = 30 \/ e = 60 \/ e = 70} (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient14] by REWRITE_TAC
              [SET_RULE `{x | x = a \/ P(x)} = a INSERT {x | P(x)}`], sufficient15;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum {e | ~(~(e = 10) /\ ~(e = 20) /\ ~(e = 30))}
                        (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum {e | ~(~(e = 10) /\ ~(e = 40) /\ ~(e = 50))}
                        (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         {e | ~(~(e = 20) /\
                                ~(e = 40) /\
                                ~(e = 50) /\
                                ~(e = 60) /\
                                ~(e = 70))}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum {e | ~(~(e = 30) /\ ~(e = 60) /\ ~(e = 70))}
                        (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient13] by REWRITE_TAC [DE_MORGAN_THM], sufficient14;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum
                         {e | ~((e = 10 ==> ~(0 IN termini G 10)) /\
                                (e = 20 ==> ~(0 IN termini G 20)) /\
                                (e = 30 ==> ~(0 IN termini G 30)) /\
                                (e = 40 ==> ~(0 IN termini G 40)) /\
                                (e = 50 ==> ~(0 IN termini G 50)) /\
                                (e = 60 ==> ~(0 IN termini G 60)) /\
                                (e = 70 ==> ~(0 IN termini G 70)))}
                        (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum
                         {e | ~((e = 10 ==> ~(1 IN termini G 10)) /\
                                (e = 20 ==> ~(1 IN termini G 20)) /\
                                (e = 30 ==> ~(1 IN termini G 30)) /\
                                (e = 40 ==> ~(1 IN termini G 40)) /\
                                (e = 50 ==> ~(1 IN termini G 50)) /\
                                (e = 60 ==> ~(1 IN termini G 60)) /\
                                (e = 70 ==> ~(1 IN termini G 70)))}
                        (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         {e | ~((e = 10 ==> ~(2 IN termini G 10)) /\
                                (e = 20 ==> ~(2 IN termini G 20)) /\
                                (e = 30 ==> ~(2 IN termini G 30)) /\
                                (e = 40 ==> ~(2 IN termini G 40)) /\
                                (e = 50 ==> ~(2 IN termini G 50)) /\
                                (e = 60 ==> ~(2 IN termini G 60)) /\
                                (e = 70 ==> ~(2 IN termini G 70)))}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum
                         {e | ~((e = 10 ==> ~(3 IN termini G 10)) /\
                                (e = 20 ==> ~(3 IN termini G 20)) /\
                                (e = 30 ==> ~(3 IN termini G 30)) /\
                                (e = 40 ==> ~(3 IN termini G 40)) /\
                                (e = 50 ==> ~(3 IN termini G 50)) /\
                                (e = 60 ==> ~(3 IN termini G 60)) /\
                                (e = 70 ==> ~(3 IN termini G 70)))}
                        (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient12] by ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH], hyp, hyp2, sufficient13;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum
                         {e | ~(e = 10 \/
                                e = 20 \/
                                e = 30 \/
                                e = 40 \/
                                e = 50 \/
                                e = 60 \/
                                e = 70
                                ==> ~(0 IN termini G e))}
                        (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum
                         {e | ~(e = 10 \/
                                e = 20 \/
                                e = 30 \/
                                e = 40 \/
                                e = 50 \/
                                e = 60 \/
                                e = 70
                                ==> ~(1 IN termini G e))}
                        (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         {e | ~(e = 10 \/
                                e = 20 \/
                                e = 30 \/
                                e = 40 \/
                                e = 50 \/
                                e = 60 \/
                                e = 70
                                ==> ~(2 IN termini G e))}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum
                         {e | ~(e = 10 \/
                                e = 20 \/
                                e = 30 \/
                                e = 40 \/
                                e = 50 \/
                                e = 60 \/
                                e = 70
                                ==> ~(3 IN termini G e))}
                        (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient11] by SIMP_TAC [TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`], hyp, hyp2, sufficient12;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum
                         {e | ~(e IN {10, 20, 30, 40, 50, 60, 70}
                                ==> ~(0 IN termini G e))}
                        (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum
                         {e | ~(e IN {10, 20, 30, 40, 50, 60, 70}
                                ==> ~(1 IN termini G e))}
                        (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         {e | ~(e IN {10, 20, 30, 40, 50, 60, 70}
                                ==> ~(2 IN termini G e))}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum
                         {e | ~(e IN {10, 20, 30, 40, 50, 60, 70}
                                ==> ~(3 IN termini G e))}
                        (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient10] by ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], hyp, hyp2, sufficient11;
            ~(forall v.
                  (v = 0
                   ==> (ODD
                        (nsum
                         {e | e IN {10, 20, 30, 40, 50, 60, 70} /\ 0 IN termini G e}
                        (localdegree G 0)) <=>
                        ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1
                   ==> (ODD
                        (nsum
                         {e | e IN {10, 20, 30, 40, 50, 60, 70} /\ 1 IN termini G e}
                        (localdegree G 1)) <=>
                        ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2
                   ==> (ODD
                        (nsum
                         {e | e IN {10, 20, 30, 40, 50, 60, 70} /\ 2 IN termini G e}
                        (localdegree G 2)) <=>
                        ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3
                   ==> (ODD
                        (nsum
                         {e | e IN {10, 20, 30, 40, 50, 60, 70} /\ 3 IN termini G e}
                        (localdegree G 3)) <=>
                        ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient9] by SIMP_TAC [TAUT `a IN s /\ k IN t <=> ~(a IN s ==> ~(k IN t))`], hyp, hyp2, sufficient10;
            ~(forall v.
                  (v = 0 ==> (ODD (degree G 0) <=> ~(a = b) /\ (0 = a \/ 0 = b))) /\
                  (v = 1 ==> (ODD (degree G 1) <=> ~(a = b) /\ (1 = a \/ 1 = b))) /\
                  (v = 2 ==> (ODD (degree G 2) <=> ~(a = b) /\ (2 = a \/ 2 = b))) /\
                  (v = 3 ==> (ODD (degree G 3) <=> ~(a = b) /\ (3 = a \/ 3 = b)))) [sufficient8] by ASM_REWRITE_TAC [degree; edges], hyp, hyp2, sufficient9;
            ~(forall v.
                  v = 0 \/ v = 1 \/ v = 2 \/ v = 3
                  ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))) [sufficient7] by SIMP_TAC [TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`], hyp, hyp2, sufficient8;
          qed by ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], hyp, hyp2, sufficient7;
        qed by ANTS_TAC, hyp, hyp2, first, second;
      end;
    qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), hyp, sufficient4;
  end;
  (forall es a b.
       graph G /\ eulerian G es (a,b)
       ==> (forall v.
                v IN vertices G
                ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))))
  ==> (forall es a b. ~eulerian G es (a,b)) [sufficient2] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), hyp, sufficient3;
  (forall es a b.
       graph G /\ eulerian G es (a,b)
       ==> (forall v.
                v IN vertices G
                ==> (ODD (degree G v) <=> ~(a = b) /\ (v = a \/ v = b))))
  ==> ~(exists es a b. eulerian G es (a,b)) [sufficient] by REWRITE_TAC [NOT_EXISTS_THM], sufficient2;
qed by MP_TAC
  (ISPEC `G:(num->bool)#(num->bool)#(num->num->bool)`
     EULERIAN_ODD), hyp, sufficient;
|miz}));;

(******

Maybe for completeness I should show the contrary: existence of Eulerian
circuit/walk if we do have the right properties, assuming the graph is
connected; cf:

http://math.arizona.edu/~lagatta/class/fa05/m105/graphtheorynotes.pdf

 *****)

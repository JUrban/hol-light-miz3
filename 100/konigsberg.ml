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
  ("@binding:100/konigsberg.ml:24:4:TERMINI_IN_VERTICES:0", {miz|!(G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) (e:?143043) 
    (v:?143065).
    (graph:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->bool)
    (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) /\
    (e:?143043) IN
    (edges:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->bool)
    (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) /\
    (v:?143065) IN
    (termini:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->?143065->bool)
    (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool))
    (e:?143043)
    ==> (v:?143065) IN
        (vertices:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143065->bool)
        (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) [1]
proof
  !(G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) (e:?143043) 
      (v:?143065).
      (!(e':?143043).
           (e':?143043) IN
           (edges:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->bool)
           (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool))
           ==> (?(a:?143065) (b:?143065).
                    (a:?143065) IN
                    (vertices:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143065->bool)
                    (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) /\
                    (b:?143065) IN
                    (vertices:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143065->bool)
                    (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) /\
                    (!(x:?143065).
                         ((x:?143065) IN
                          (termini:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->?143065->bool)
                          (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool))
                          (e':?143043)) =
                         ((x:?143065) = (a:?143065) \/
                          (x:?143065) = (b:?143065))))) /\
      (e:?143043) IN
      (edges:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->bool)
      (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) /\
      (v:?143065) IN
      (termini:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143043->?143065->bool)
      (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool))
      (e:?143043)
      ==> (v:?143065) IN
          (vertices:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)->?143065->bool)
          (G:(?143043->bool)#(?143065->bool)#(?143043->?143065->bool)) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [graph; EXTENSION; IN_INSERT; NOT_IN_EMPTY]),2;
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
(!(G:(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)).
     (edges:(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)->?143175->bool)
     ((delete_edge:?143175->(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)->(?143175->bool)#(?143137->bool)#(?143175->?143137->bool))
      (e:?143175)
     (G:(?143175->bool)#(?143137->bool)#(?143175->?143137->bool))) =
     (edges:(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)->?143175->bool)
     (G:(?143175->bool)#(?143137->bool)#(?143175->?143137->bool)) DELETE
     (e:?143175)) /\
(!(G:(?143175->bool)#(?143158->bool)#(?143175->?143158->bool)).
     (vertices:(?143175->bool)#(?143158->bool)#(?143175->?143158->bool)->?143158->bool)
     ((delete_edge:?143175->(?143175->bool)#(?143158->bool)#(?143175->?143158->bool)->(?143175->bool)#(?143158->bool)#(?143175->?143158->bool))
      (e:?143175)
     (G:(?143175->bool)#(?143158->bool)#(?143175->?143158->bool))) =
     (vertices:(?143175->bool)#(?143158->bool)#(?143175->?143158->bool)->?143158->bool)
     (G:(?143175->bool)#(?143158->bool)#(?143175->?143158->bool))) /\
(!(G:(?143175->bool)#(?143176->bool)#(?143175->?143176->bool)).
     (termini:(?143175->bool)#(?143176->bool)#(?143175->?143176->bool)->?143175->?143176->bool)
     ((delete_edge:?143175->(?143175->bool)#(?143176->bool)#(?143175->?143176->bool)->(?143175->bool)#(?143176->bool)#(?143175->?143176->bool))
      (e:?143175)
     (G:(?143175->bool)#(?143176->bool)#(?143175->?143176->bool))) =
     (termini:(?143175->bool)#(?143176->bool)#(?143175->?143176->bool)->?143175->?143176->bool)
     (G:(?143175->bool)#(?143176->bool)#(?143175->?143176->bool))) [1] by REWRITE_TAC [FORALL_PAIR_THM; delete_edge; edges; vertices; termini];
|miz}));;

let GRAPH_DELETE_EDGE = Miz3_inline.prove
 (`!G e. graph G ==> graph(delete_edge e G)`,
  ("@binding:100/konigsberg.ml:49:4:GRAPH_DELETE_EDGE:0", {miz|!(G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) (e:?143189).
    (graph:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->bool)
    (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))
    ==> (graph:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->bool)
        ((delete_edge:?143189->(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))
         (e:?143189)
        (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))) [1]
proof
  !(G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) (e:?143189).
      (!(e':?143189).
           (e':?143189) IN
           (edges:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143189->bool)
           (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))
           ==> (?(a:?143190) (b:?143190).
                    (a:?143190) IN
                    (vertices:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143190->bool)
                    (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) /\
                    (b:?143190) IN
                    (vertices:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143190->bool)
                    (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) /\
                    (termini:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143189->?143190->bool)
                    (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))
                    (e':?143189) =
                    {(a:?143190), (b:?143190)}))
      ==> (!(e':?143189).
               (e':?143189) IN
               (edges:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143189->bool)
               (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) /\
               ~((e':?143189) = (e:?143189))
               ==> (?(a:?143190) (b:?143190).
                        (a:?143190) IN
                        (vertices:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143190->bool)
                        (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) /\
                        (b:?143190) IN
                        (vertices:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143190->bool)
                        (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)) /\
                        (termini:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool)->?143189->?143190->bool)
                        (G:(?143189->bool)#(?143190->bool)#(?143189->?143190->bool))
                        (e':?143189) =
                        {(a:?143190), (b:?143190)})) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [graph; DELETE_EDGE_CLAUSES; IN_DELETE]),2;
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
  ("@binding:100/konigsberg.ml:74:4:DEGREE_DELETE_EDGE:0", {miz|!(G:(E->bool)#(V->bool)#(E->V->bool)) (e:E) (v:V).
    (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
    (G:(E->bool)#(V->bool)#(E->V->bool)) /\
    (locally_finite:(E->bool)#(V->bool)#(E->V->bool)->bool)
    (G:(E->bool)#(V->bool)#(E->V->bool)) /\
    (e:E) IN
    (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
    (G:(E->bool)#(V->bool)#(E->V->bool))
    ==> (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
        (G:(E->bool)#(V->bool)#(E->V->bool))
        (v:V) =
        (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool))
            (e:E) =
            {(v:V)}
         then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
              ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e:E)
              (G:(E->bool)#(V->bool)#(E->V->bool)))
              (v:V) +
              2
         else if (v:V) IN
                 (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
              then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                   ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                    (e:E)
                   (G:(E->bool)#(V->bool)#(E->V->bool)))
                   (v:V) +
                   1
              else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                   ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                    (e:E)
                   (G:(E->bool)#(V->bool)#(E->V->bool)))
                   (v:V)) [1]
proof
  !(e:E) (G:(E->bool)#(V->bool)#(E->V->bool)) (v:V).
      (e:E) IN
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (locally_finite:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
          (G:(E->bool)#(V->bool)#(E->V->bool))
          (v:V) =
          (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G:(E->bool)#(V->bool)#(E->V->bool))
              (e:E) =
              {(v:V)}
           then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                (G:(E->bool)#(V->bool)#(E->V->bool)))
                (v:V) +
                2
           else if (v:V) IN
                   (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G:(E->bool)#(V->bool)#(E->V->bool))
                   (e:E)
                then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                      (e:E)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
                     (v:V) +
                     1
                else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                      (e:E)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
                     (v:V)) [2]
  proof
    let e be E;
    let G be (E->bool)#(V->bool)#(E->V->bool);
    let v be V;
    assume (e:E) IN
           (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool)) [3];
    assume (locally_finite:(E->bool)#(V->bool)#(E->V->bool)->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool)) [4];
    assume (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool)) [5];
    (((!) :(E->bool)->bool)
     (\(x :E).
      ((((=) :bool->bool->bool)
        ((((IN) :E->(E->bool)->bool) (x :E))
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((IN) :E->(E->bool)->bool) (e' :E))
                  ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E))))))))
       ((((IN) :E->(E->bool)->bool) (x :E))
        ((((COND :bool->(E->bool)->(E->bool)->E->bool)
           ((((IN) :V->(V->bool)->bool) (v :V))
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
          ((((INSERT) :E->(E->bool)->E->bool) (e :E))
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E))))))))
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E))))))))))) [6]
    proof
      let x be E;
      (v:V) IN
      (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      (e:E)
      ==> ((x:E) IN
           {(e':E) | (e':E) IN
                     (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                     (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e':E)}) =
          ((x:E) IN
           (e:E) INSERT
           {(e':E) | ((e':E) IN
                      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                      ~((e':E) = (e:E))) /\
                     (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e':E)}) [7]
      proof
        assume (v:V) IN
               (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E) [8];
        ((x:E) IN
         (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool)) /\
         (v:V) IN
         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool))
         (x:E)) =
        ((x:E) = (e:E) \/
         ((x:E) IN
          (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool)) /\
          ~((x:E) = (e:E))) /\
         (v:V) IN
         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool))
         (x:E)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),5,4,3,8,9;
      ~((v:V) IN
        (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
        (G:(E->bool)#(V->bool)#(E->V->bool))
        (e:E))
      ==> ((x:E) IN
           {(e':E) | (e':E) IN
                     (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                     (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e':E)}) =
          ((x:E) IN
           {(e':E) | ((e':E) IN
                      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                      ~((e':E) = (e:E))) /\
                     (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e':E)}) [10]
      proof
        assume ~((v:V) IN
                 (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)) [11];
        ((x:E) IN
         (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool)) /\
         (v:V) IN
         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool))
         (x:E)) =
        (((x:E) IN
          (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool)) /\
          ~((x:E) = (e:E))) /\
         (v:V) IN
         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
         (G:(E->bool)#(V->bool)#(E->V->bool))
         (x:E)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),5,4,3,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,10;
    ((((=) :(E->bool)->(E->bool)->bool)
      ((GSPEC :(E->bool)->E->bool)
       (\(v' :E).
        (((?) :(E->bool)->bool)
         (\(e' :E).
          ((((SETSPEC :E->bool->E->bool) (v' :E))
            ((((/\) :bool->bool->bool)
              ((((IN) :E->(E->bool)->bool) (e' :E))
               ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                (G :(E->bool)#(V->bool)#(E->V->bool)))))
             ((((IN) :V->(V->bool)->bool) (v :V))
              (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
           (e' :E)))))))
     ((((COND :bool->(E->bool)->(E->bool)->E->bool)
        ((((IN) :V->(V->bool)->bool) (v :V))
         (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
           (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
       ((((INSERT) :E->(E->bool)->E->bool) (e :E))
        ((GSPEC :(E->bool)->E->bool)
         (\(v' :E).
          (((?) :(E->bool)->bool)
           (\(e' :E).
            ((((SETSPEC :E->bool->E->bool) (v' :E))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :E->(E->bool)->bool) (e' :E))
                   ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool)))))
                 (((~) :bool->bool)
                  ((((=) :E->E->bool) (e' :E)) (e :E)))))
               ((((IN) :V->(V->bool)->bool) (v :V))
                (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
             (e' :E))))))))
      ((GSPEC :(E->bool)->E->bool)
       (\(v' :E).
        (((?) :(E->bool)->bool)
         (\(e' :E).
          ((((SETSPEC :E->bool->E->bool) (v' :E))
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :E->(E->bool)->bool) (e' :E))
                 ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool)))))
               (((~) :bool->bool) ((((=) :E->E->bool) (e' :E)) (e :E)))))
             ((((IN) :V->(V->bool)->bool) (v :V))
              (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
           (e' :E)))))))) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION]),5,4,3,6;
    ((((==>) :bool->bool->bool)
      ((((IN) :V->(V->bool)->bool) (v :V))
       (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
         (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
     ((((=) :num->num->bool)
       (((nsum :(E->bool)->(E->num)->num)
         ((((COND :bool->(E->bool)->(E->bool)->E->bool)
            ((((IN) :V->(V->bool)->bool) (v :V))
             (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
           ((((INSERT) :E->(E->bool)->E->bool) (e :E))
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E))))))))
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E))))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
      ((((COND :bool->num->num->num)
         ((((=) :(V->bool)->(V->bool)->bool)
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
          ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((COND :bool->num->num->num)
          ((((IN) :V->(V->bool)->bool) (v :V))
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))))) [14]
    proof
      assume (v:V) IN
             (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool))
             (e:E) [15];
      (FINITE:(E->bool)->bool)
      {(e:E) | (e:E) IN
               (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool)) /\
               (v:V) IN
               (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E)} [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [locally_finite; TERMINI_IN_VERTICES]),5,4,3,15;
      ((((/\) :bool->bool->bool)
        ((FINITE :(E->bool)->bool)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((IN) :E->(E->bool)->bool) (e' :E))
                  ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E))))))))
       ((((SUBSET) :(E->bool)->(E->bool)->bool)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E)))))))
        ((GSPEC :(E->bool)->E->bool)
         (\(v' :E).
          (((?) :(E->bool)->bool)
           (\(e' :E).
            ((((SETSPEC :E->bool->E->bool) (v' :E))
              ((((/\) :bool->bool->bool)
                ((((IN) :E->(E->bool)->bool) (e' :E))
                 ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool)))))
               ((((IN) :V->(V->bool)->bool) (v :V))
                (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
             (e' :E)))))))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; SUBSET]),5,4,3,15,16;
      ?(t:E->bool).
          (FINITE:(E->bool)->bool) (t:E->bool) /\
          {(e':E) | ((e':E) IN
                     (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                     ~((e':E) = (e:E))) /\
                    (v:V) IN
                    (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (e':E)} SUBSET
          (t:E->bool) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{e:E | e IN edges G /\\ (v:V) IN termini G e}")),5,4,3,15,17;
      (FINITE:(E->bool)->bool)
      {(e':E) | ((e':E) IN
                 (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                 ~((e':E) = (e:E))) /\
                (v:V) IN
                (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                (e':E)} [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,15,18;
      !(x:E).
          (x:E) IN
          {(e':E) | ((e':E) IN
                     (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                     ~((e':E) = (e:E))) /\
                    (v:V) IN
                    (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (e':E)}
          ==> (localdegree:(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e:E)
              (G:(E->bool)#(V->bool)#(E->V->bool)))
              (v:V)
              (x:E) =
              (localdegree:(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G:(E->bool)#(V->bool)#(E->V->bool))
              (v:V)
              (x:E) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [localdegree; DELETE_EDGE_CLAUSES]),5,4,3,15;
      ((((=) :num->num->bool)
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
       (((nsum :(E->bool)->(E->num)->num)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E)))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),5,4,3,15,20;
      ((((==>) :bool->bool->bool)
        ((((=) :(V->bool)->(V->bool)->bool)
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
         ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
       ((((=) :num->num->bool)
         ((((+) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
        ((((COND :bool->num->num->num) (T :bool))
          ((((+) :num->num->num)
            (((nsum :(E->bool)->(E->num)->num)
              ((GSPEC :(E->bool)->E->bool)
               (\(v' :E).
                (((?) :(E->bool)->bool)
                 (\(e' :E).
                  ((((SETSPEC :E->bool->E->bool) (v' :E))
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :E->(E->bool)->bool) (e' :E))
                         ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                          (G :(E->bool)#(V->bool)#(E->V->bool)))))
                       (((~) :bool->bool)
                        ((((=) :E->E->bool) (e' :E)) (e :E)))))
                     ((((IN) :V->(V->bool)->bool) (v :V))
                      (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                   (e' :E)))))))
             (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
               (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [22]
      proof
        assume (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E) =
               {(v:V)} [23];
        ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
        ((((+) :num->num->num)
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))) [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,15,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,23,24;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(V->bool)->(V->bool)->bool)
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
          ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool)))))
       ((((=) :num->num->bool)
         ((((+) :num->num->num)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
        ((((COND :bool->num->num->num) (F :bool))
          ((((+) :num->num->num)
            (((nsum :(E->bool)->(E->num)->num)
              ((GSPEC :(E->bool)->E->bool)
               (\(v' :E).
                (((?) :(E->bool)->bool)
                 (\(e' :E).
                  ((((SETSPEC :E->bool->E->bool) (v' :E))
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :E->(E->bool)->bool) (e' :E))
                         ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                          (G :(E->bool)#(V->bool)#(E->V->bool)))))
                       (((~) :bool->bool)
                        ((((=) :E->E->bool) (e' :E)) (e :E)))))
                     ((((IN) :V->(V->bool)->bool) (v :V))
                      (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                   (e' :E)))))))
             (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
               (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [25]
      proof
        assume ~((termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E) =
                 {(v:V)}) [26];
        ((((=) :num->num->bool)
          ((((+) :num->num->num)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,15,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,26,27;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((((COND :bool->num->num->num)
             ((((=) :(V->bool)->(V->bool)->bool)
               (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
              ((((INSERT) :V->(V->bool)->V->bool) (v :V))
               (EMPTY :V->bool))))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,15,22,25;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((((COND :bool->num->num->num)
             ((((=) :(V->bool)->(V->bool)->bool)
               (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
              ((((INSERT) :V->(V->bool)->V->bool) (v :V))
               (EMPTY :V->bool))))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "nsum {e':E | (e' IN edges G /\\ ~(e' = e)) /\\ (v:V) IN termini G e'}\n         (localdegree (delete_edge e G) v) =\n    nsum {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}\n         (localdegree G v)")
  SUBST1_TAC),5,4,3,15,21,28;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)) (e :E)))
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [localdegree]),5,4,3,15,29;
      ((((=) :num->num->bool)
        ((((COND :bool->num->num->num)
           ((((IN) :E->(E->bool)->bool) (e :E))
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E))))))))
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
         ((((+) :num->num->num)
           ((((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V)) (e :E)))
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,15,30;
      ((((=) :num->num->bool)
        (((nsum :(E->bool)->(E->num)->num)
          ((((INSERT) :E->(E->bool)->E->bool) (e :E))
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E))))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE {e':E | (e' IN edges G /\\ ~(e' = e)) /\\ (v:V) IN termini G e'}")
  (fun th -> SIMP_TAC [NSUM_CLAUSES; th])),5,4,3,15,19,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,32;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :V->(V->bool)->bool) (v :V))
        (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
          (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))))
     ((((=) :num->num->bool)
       (((nsum :(E->bool)->(E->num)->num)
         ((((COND :bool->(E->bool)->(E->bool)->E->bool)
            ((((IN) :V->(V->bool)->bool) (v :V))
             (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
           ((((INSERT) :E->(E->bool)->E->bool) (e :E))
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E))))))))
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E))))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
      ((((COND :bool->num->num->num)
         ((((=) :(V->bool)->(V->bool)->bool)
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
          ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((COND :bool->num->num->num)
          ((((IN) :V->(V->bool)->bool) (v :V))
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))))) [33]
    proof
      assume ~((v:V) IN
               (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E)) [34];
      ((((==>) :bool->bool->bool)
        ((((=) :(V->bool)->(V->bool)->bool)
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
         ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
       ((((=) :num->num->bool)
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))) [35]
      proof
        assume (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E) =
               {(v:V)} [36];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_SING; EXTENSION]),5,4,3,34,36;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(V->bool)->(V->bool)->bool)
           (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
             (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
          ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool)))))
       ((((=) :num->num->bool)
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))) [37]
      proof
        assume ~((termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E) =
                 {(v:V)}) [38];
        !(x:E).
            ((x:E) IN
             (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
             ~((x:E) = (e:E))) /\
            (v:V) IN
            (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool))
            (x:E)
            ==> (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (x:E) =
                    {(v:V)}
                 then 2
                 else if (v:V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool))
                         (x:E)
                      then 1
                      else 0) =
                (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                     (e:E)
                    (G:(E->bool)#(V->bool)#(E->V->bool)))
                    (x:E) =
                    {(v:V)}
                 then 2
                 else if (v:V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                          (e:E)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
                         (x:E)
                      then 1
                      else 0) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [DELETE_EDGE_CLAUSES]),5,4,3,34,38;
        !(x:E).
            (x:E) IN
            {(e':E) | ((e':E) IN
                       (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                       ~((e':E) = (e:E))) /\
                      (v:V) IN
                      (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G:(E->bool)#(V->bool)#(E->V->bool))
                      (e':E)}
            ==> (localdegree:(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                (v:V)
                (x:E) =
                (localdegree:(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
                ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                (G:(E->bool)#(V->bool)#(E->V->bool)))
                (v:V)
                (x:E) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; localdegree]),5,4,3,34,38,39;
        ((((=) :num->num->bool)
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
        (((nsum :(E->bool)->(E->num)->num)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E)))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
            (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V)))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),5,4,3,34,38,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,34,38,41;
      ((((=) :num->num->bool)
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
       ((((COND :bool->num->num->num)
          ((((=) :(V->bool)->(V->bool)->bool)
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
           ((((INSERT) :V->(V->bool)->V->bool) (v :V))
            (EMPTY :V->bool))))
         ((((+) :num->num->num)
           (((nsum :(E->bool)->(E->num)->num)
             ((GSPEC :(E->bool)->E->bool)
              (\(v' :E).
               (((?) :(E->bool)->bool)
                (\(e' :E).
                 ((((SETSPEC :E->bool->E->bool) (v' :E))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :E->(E->bool)->bool) (e' :E))
                        ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G :(E->bool)#(V->bool)#(E->V->bool)))))
                      (((~) :bool->bool)
                       ((((=) :E->E->bool) (e' :E)) (e :E)))))
                    ((((IN) :V->(V->bool)->bool) (v :V))
                     (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                  (e' :E)))))))
            (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
              (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((nsum :(E->bool)->(E->num)->num)
          ((GSPEC :(E->bool)->E->bool)
           (\(v' :E).
            (((?) :(E->bool)->bool)
             (\(e' :E).
              ((((SETSPEC :E->bool->E->bool) (v' :E))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :E->(E->bool)->bool) (e' :E))
                     ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool)))))
                   (((~) :bool->bool)
                    ((((=) :E->E->bool) (e' :E)) (e :E)))))
                 ((((IN) :V->(V->bool)->bool) (v :V))
                  (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
               (e' :E)))))))
         (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
           (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,34,35,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,34,42;
    ((((=) :num->num->bool)
      (((nsum :(E->bool)->(E->num)->num)
        ((((COND :bool->(E->bool)->(E->bool)->E->bool)
           ((((IN) :V->(V->bool)->bool) (v :V))
            (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
              (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
          ((((INSERT) :E->(E->bool)->E->bool) (e :E))
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E))))))))
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E))))))))
       (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
         (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
     ((((COND :bool->num->num->num)
        ((((=) :(V->bool)->(V->bool)->bool)
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
         ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
       ((((+) :num->num->num)
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
              (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((COND :bool->num->num->num)
         ((((IN) :V->(V->bool)->bool) (v :V))
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((nsum :(E->bool)->(E->num)->num)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E)))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
            (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V)))))) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(v:V) IN termini G (e:E)")),5,4,3,14,33;
    ((((=) :num->num->bool)
      (((nsum :(E->bool)->(E->num)->num)
        ((GSPEC :(E->bool)->E->bool)
         (\(v' :E).
          (((?) :(E->bool)->bool)
           (\(e' :E).
            ((((SETSPEC :E->bool->E->bool) (v' :E))
              ((((/\) :bool->bool->bool)
                ((((IN) :E->(E->bool)->bool) (e' :E))
                 ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool)))))
               ((((IN) :V->(V->bool)->bool) (v :V))
                (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                  (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
             (e' :E)))))))
       (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
         (G :(E->bool)#(V->bool)#(E->V->bool))) (v :V))))
     ((((COND :bool->num->num->num)
        ((((=) :(V->bool)->(V->bool)->bool)
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E)))
         ((((INSERT) :V->(V->bool)->V->bool) (v :V)) (EMPTY :V->bool))))
       ((((+) :num->num->num)
         (((nsum :(E->bool)->(E->num)->num)
           ((GSPEC :(E->bool)->E->bool)
            (\(v' :E).
             (((?) :(E->bool)->bool)
              (\(e' :E).
               ((((SETSPEC :E->bool->E->bool) (v' :E))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :E->(E->bool)->bool) (e' :E))
                      ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                       (G :(E->bool)#(V->bool)#(E->V->bool)))))
                    (((~) :bool->bool)
                     ((((=) :E->E->bool) (e' :E)) (e :E)))))
                  ((((IN) :V->(V->bool)->bool) (v :V))
                   (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                (e' :E)))))))
          (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
            (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
              (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((COND :bool->num->num->num)
         ((((IN) :V->(V->bool)->bool) (v :V))
          (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G :(E->bool)#(V->bool)#(E->V->bool))) (e :E))))
        ((((+) :num->num->num)
          (((nsum :(E->bool)->(E->num)->num)
            ((GSPEC :(E->bool)->E->bool)
             (\(v' :E).
              (((?) :(E->bool)->bool)
               (\(e' :E).
                ((((SETSPEC :E->bool->E->bool) (v' :E))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :E->(E->bool)->bool) (e' :E))
                       ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                        (G :(E->bool)#(V->bool)#(E->V->bool)))))
                     (((~) :bool->bool)
                      ((((=) :E->E->bool) (e' :E)) (e :E)))))
                   ((((IN) :V->(V->bool)->bool) (v :V))
                    (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                      (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
                 (e' :E)))))))
           (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
             (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
               (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((nsum :(E->bool)->(E->num)->num)
         ((GSPEC :(E->bool)->E->bool)
          (\(v' :E).
           (((?) :(E->bool)->bool)
            (\(e' :E).
             ((((SETSPEC :E->bool->E->bool) (v' :E))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :E->(E->bool)->bool) (e' :E))
                    ((edges :(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                     (G :(E->bool)#(V->bool)#(E->V->bool)))))
                  (((~) :bool->bool)
                   ((((=) :E->E->bool) (e' :E)) (e :E)))))
                ((((IN) :V->(V->bool)->bool) (v :V))
                 (((termini :(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                   (G :(E->bool)#(V->bool)#(E->V->bool))) (e' :E)))))
              (e' :E)))))))
        (((localdegree :(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
          (((delete_edge :E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
            (e :E)) (G :(E->bool)#(V->bool)#(E->V->bool)))) (v :V)))))) [44] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{e:E | e IN edges G /\\ (v:V) IN termini G e} =\n        if v IN termini G e\n        then e INSERT {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}\n        else {e' | (e' IN edges G /\\ ~(e' = e)) /\\ v IN termini G e'}")
  SUBST1_TAC),5,4,3,13,43;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [degree; DELETE_EDGE_CLAUSES; IN_DELETE]),5,4,3,44;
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
  ("@binding:100/konigsberg.ml:127:4:EULERIAN_FINITE:0", {miz|!(G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) (es:(?143807)list) 
    (ab:?143808#?143808).
    (eulerian:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->(?143807)list->?143808#?143808->bool)
    (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool))
    (es:(?143807)list)
    (ab:?143808#?143808)
    ==> (FINITE:(?143807->bool)->bool)
        ((edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
        (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool))) [1]
proof
  (!(G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) (a:?143808).
       (a:?143808) IN
       (vertices:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143808->bool)
       (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) /\
       (edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
       (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) =
       {}
       ==> (FINITE:(?143807->bool)->bool)
           ((edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
           (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)))) /\
  (!(G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) (a:?143808) 
       (b:?143808) (c:?143808) (e:?143807) (es:(?143807)list).
       (e:?143807) IN
       (edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
       (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)) /\
       (connects:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->?143808#?143808->bool)
       (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool))
       (e:?143807)
       ((a:?143808),(b:?143808)) /\
       (FINITE:(?143807->bool)->bool)
       ((edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
       ((delete_edge:?143807->(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->(?143807->bool)#(?143808->bool)#(?143807->?143808->bool))
        (e:?143807)
       (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool))))
       ==> (FINITE:(?143807->bool)->bool)
           ((edges:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)->?143807->bool)
           (G:(?143807->bool)#(?143808->bool)#(?143807->?143808->bool)))) [2]
    by SIMP_TAC [DELETE_EDGE_CLAUSES; FINITE_DELETE; FINITE_RULES];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC eulerian_INDUCT),2;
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
  ("@binding:100/konigsberg.ml:136:4:EULERIAN_ODD_LEMMA:0", {miz|!(G:(E->bool)#(V->bool)#(E->V->bool)) (es:(E)list) 
    (ab:V#V).
    (eulerian:(E->bool)#(V->bool)#(E->V->bool)->(E)list->V#V->bool)
    (G:(E->bool)#(V->bool)#(E->V->bool))
    (es:(E)list)
    (ab:V#V)
    ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
        (G:(E->bool)#(V->bool)#(E->V->bool))
    ==> (FINITE:(E->bool)->bool)
        ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
        (G:(E->bool)#(V->bool)#(E->V->bool))) /\
        (!(v:V).
             (v:V) IN
             (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool))
             ==> (ODD:num->bool)
                 ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                  (G:(E->bool)#(V->bool)#(E->V->bool))
                 (v:V)) =
                 (~((FST:V#V->V) (ab:V#V) = (SND:V#V->V) (ab:V#V)) /\
                  ((v:V) = (FST:V#V->V) (ab:V#V) \/
                   (v:V) = (SND:V#V->V) (ab:V#V)))) [1]
proof
  !(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V).
      (a:V) IN
      (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) =
      {}
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (FINITE:(E->bool)->bool) {} /\
          (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> ~(ODD:num->bool)
                    ((nsum:(E->bool)->(E->num)->num) {}
                    ((localdegree:(E->bool)#(V->bool)#(E->V->bool)->V->E->num)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                    (v:V)))) [2]
    by SIMP_TAC [NSUM_CLAUSES; FINITE_RULES; ARITH];
  !(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V).
      (a:V) IN
      (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) =
      {}
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (FINITE:(E->bool)->bool)
          ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))) /\
          (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((FST:V#V->V) ((a:V),(a:V)) =
                      (SND:V#V->V) ((a:V),(a:V))) /\
                    ((v:V) = (FST:V#V->V) ((a:V),(a:V)) \/
                     (v:V) = (SND:V#V->V) ((a:V),(a:V))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [degree; NOT_IN_EMPTY; SET_RULE (parse_term "{x | F} = {}")]),2;
  !(e:E) (b:V) (a:V) (c:V) (G:(E->bool)#(V->bool)#(E->V->bool)).
      (e:E) IN
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      (e:E)
      ((a:V),(b:V)) /\
      ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
        (e:E)
       (G:(E->bool)#(V->bool)#(E->V->bool)))
       ==> (FINITE:(E->bool)->bool)
           ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))) /\
           (!(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (ODD:num->bool)
                    ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                      (e:E)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
                    (v:V)) =
                    (~((b:V) = (c:V)) /\
                     ((v:V) = (b:V) \/ (v:V) = (c:V)))))
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((a:V) = (c:V)) /\
                    ((v:V) = (a:V) \/ (v:V) = (c:V)))) [4]
  proof
    let e be E;
    let b a c be V;
    let G be (E->bool)#(V->bool)#(E->V->bool);
    (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
    (G:(E->bool)#(V->bool)#(E->V->bool))
    ==> (e:E) IN
        (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
        (G:(E->bool)#(V->bool)#(E->V->bool)) /\
        (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
        (G:(E->bool)#(V->bool)#(E->V->bool))
        (e:E)
        ((a:V),(b:V)) /\
        ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
         ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
          (e:E)
         (G:(E->bool)#(V->bool)#(E->V->bool)))
         ==> (FINITE:(E->bool)->bool)
             ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool))) /\
             (!(v:V).
                  (v:V) IN
                  (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                  (G:(E->bool)#(V->bool)#(E->V->bool))
                  ==> (ODD:num->bool)
                      ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V)) =
                      (~((b:V) = (c:V)) /\
                       ((v:V) = (b:V) \/ (v:V) = (c:V)))))
    ==> (!(v:V).
             (v:V) IN
             (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool))
             ==> (ODD:num->bool)
                 ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                  (G:(E->bool)#(V->bool)#(E->V->bool))
                 (v:V)) =
                 (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V)))) [5]
    proof
      assume (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool)) [6];
      (!(v:V).
           (v:V) IN
           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))
           ==> (ODD:num->bool)
               ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                (G:(E->bool)#(V->bool)#(E->V->bool)))
               (v:V)) =
               (~((b:V) = (c:V)) /\ ((v:V) = (b:V) \/ (v:V) = (c:V))))
      ==> (FINITE:(E->bool)->bool)
          ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool)))
      ==> (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
          (e:E)
          ((a:V),(b:V))
      ==> (e:E) IN
          (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((a:V) = (c:V)) /\
                    ((v:V) = (a:V) \/ (v:V) = (c:V)))) [7]
      proof
        assume !(v:V).
                   (v:V) IN
                   (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                   (G:(E->bool)#(V->bool)#(E->V->bool))
                   ==> (ODD:num->bool)
                       ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V)) =
                       (~((b:V) = (c:V)) /\
                        ((v:V) = (b:V) \/ (v:V) = (c:V))) [8];
        assume (FINITE:(E->bool)->bool)
               ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))) [9];
        assume (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               (e:E)
               ((a:V),(b:V)) [10];
        assume (e:E) IN
               (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool)) [11];
        !(v:V).
            (v:V) IN
            (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool))
            ==> (ODD:num->bool)
                ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [12]
        proof
          let v be V;
          (v:V) IN
          (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
          ==> (ODD:num->bool)
              ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
               (G:(E->bool)#(V->bool)#(E->V->bool))
              (v:V)) =
              (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [13]
          proof
            assume (v:V) IN
                   (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                   (G:(E->bool)#(V->bool)#(E->V->bool)) [14];
            !(v':V).
                (v':V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (FINITE:(E->bool)->bool)
                    {(e:E) | (e:E) IN
                             (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                             (v':V) IN
                             (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool))
                             (e:E)} [15]
            proof
              let v' be V;
              (v':V) IN
              (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
              (G:(E->bool)#(V->bool)#(E->V->bool))
              ==> (FINITE:(E->bool)->bool)
                  {(e:E) | (e:E) IN
                           (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                           (v':V) IN
                           (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool))
                           (e:E)} [16]
              proof
                assume (v':V) IN
                       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)) [17];
                (FINITE:(E->bool)->bool)
                ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))) /\
                {(e:E) | (e:E) IN
                         (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                         (v':V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)} SUBSET
                (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool)) [18]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),6,11,10,9,8,14,17;
                ?(t:E->bool).
                    (FINITE:(E->bool)->bool) (t:E->bool) /\
                    {(e:E) | (e:E) IN
                             (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                             (v':V) IN
                             (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool))
                             (e:E)} SUBSET
                    (t:E->bool) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "edges(G:(E->bool)#(V->bool)#(E->V->bool))")),6,11,10,9,8,14,17,18;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,11,10,9,8,14,17,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,11,10,9,8,14,16;
            !(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (FINITE:(E->bool)->bool)
                    {(e:E) | (e:E) IN
                             (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                             (v:V) IN
                             (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                             (G:(E->bool)#(V->bool)#(E->V->bool))
                             (e:E)} [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,11,10,9,8,14,15;
            (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool)) /\
            (locally_finite:(E->bool)#(V->bool)#(E->V->bool)->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool)) /\
            (e:E) IN
            (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [locally_finite]),6,11,10,9,8,14,20;
            (b:V) = (a:V)
            ==> (!(v':V).
                     (v':V) = (a:V) \/ (v':V) = (b:V)
                     ==> (v':V) IN
                         (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if {(a:V), (b:V)} = {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) = (a:V) \/ (v:V) = (b:V)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [22]
            proof
              assume (b:V) = (a:V) [23];
              (v:V) = (a:V)
              ==> (!(v':V).
                       (v':V) = (a:V)
                       ==> (v':V) IN
                           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                   ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                    (e:E)
                   (G:(E->bool)#(V->bool)#(E->V->bool)))
                   (v:V) +
                   2) =
                  (~((a:V) = (c:V)) /\ ((T:bool) \/ (v:V) = (c:V))) [24]
              proof
                assume (v:V) = (a:V) [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,23,25;
              ~((v:V) = (a:V))
              ==> (!(v':V).
                       (v':V) = (a:V)
                       ==> (v':V) IN
                           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  (if (F:bool)
                   then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V) +
                        1
                   else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V)) =
                  (~((a:V) = (c:V)) /\ ((F:bool) \/ (v:V) = (c:V))) [26]
              proof
                assume ~((v:V) = (a:V)) [27];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,23,27;
              (!(v':V).
                   (v':V) = (a:V)
                   ==> (v':V) IN
                       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  (if (v:V) = (a:V)
                   then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V) +
                        2
                   else if (v:V) = (a:V)
                        then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V) +
                             1
                        else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V)) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,11,9,8,14,23,24,26;
              (!(v':V).
                   (v':V) = (a:V)
                   ==> (v':V) IN
                       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  (if {(a:V), (a:V)} = {(v:V)}
                   then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V) +
                        2
                   else if (v:V) = (a:V)
                        then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V) +
                             1
                        else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V)) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{a,a} = {v} <=> v = a")]),6,11,9,8,14,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,11,9,8,14,23,29;
            ~((b:V) = (a:V))
            ==> (!(v':V).
                     (v':V) = (a:V) \/ (v':V) = (b:V)
                     ==> (v':V) IN
                         (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if {(a:V), (b:V)} = {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) = (a:V) \/ (v:V) = (b:V)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [30]
            proof
              assume ~((b:V) = (a:V)) [31];
              (v:V) = (a:V) \/ (v:V) = (b:V)
              ==> (!(v':V).
                       (v':V) = (a:V) \/ (v':V) = (b:V)
                       ==> (v':V) IN
                           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                   ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                    (e:E)
                   (G:(E->bool)#(V->bool)#(E->V->bool)))
                   (v:V) +
                   1) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [32]
              proof
                assume (v:V) = (a:V) \/ (v:V) = (b:V) [33];
                (!(v':V).
                     (v':V) = (a:V) \/ (v':V) = (b:V)
                     ==> (v':V) IN
                         (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
                ==> ~(~((b:V) = (c:V)) /\
                      ((v:V) = (b:V) \/ (v:V) = (c:V))) =
                    (~((a:V) = (c:V)) /\
                     ((v:V) = (a:V) \/ (v:V) = (c:V))) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,11,9,8,14,31,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,31,33,34;
              ~((v:V) = (a:V) \/ (v:V) = (b:V))
              ==> (!(v':V).
                       (v':V) = (a:V) \/ (v':V) = (b:V)
                       ==> (v':V) IN
                           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                   ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                    (e:E)
                   (G:(E->bool)#(V->bool)#(E->V->bool)))
                  (v:V)) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [35]
              proof
                assume ~((v:V) = (a:V) \/ (v:V) = (b:V)) [36];
                (!(v':V).
                     (v':V) = (a:V) \/ (v':V) = (b:V)
                     ==> (v':V) IN
                         (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
                ==> (~((b:V) = (c:V)) /\
                     ((v:V) = (b:V) \/ (v:V) = (c:V))) =
                    (~((a:V) = (c:V)) /\
                     ((v:V) = (a:V) \/ (v:V) = (c:V))) [37]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,11,9,8,14,31,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ODD_ADD; ARITH]),6,11,9,8,14,31,36,37;
              (!(v':V).
                   (v':V) = (a:V) \/ (v':V) = (b:V)
                   ==> (v':V) IN
                       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  (if (v:V) = (a:V) \/ (v:V) = (b:V)
                   then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V) +
                        1
                   else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V)) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,11,9,8,14,31,32,35;
              (!(v':V).
                   (v':V) = (a:V) \/ (v':V) = (b:V)
                   ==> (v':V) IN
                       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
              ==> (ODD:num->bool)
                  (if {(a:V), (b:V)} = {(v:V)}
                   then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                        (G:(E->bool)#(V->bool)#(E->V->bool)))
                        (v:V) +
                        2
                   else if (v:V) = (a:V) \/ (v:V) = (b:V)
                        then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V) +
                             1
                        else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                             ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                              (e:E)
                             (G:(E->bool)#(V->bool)#(E->V->bool)))
                             (v:V)) =
                  (~((a:V) = (c:V)) /\
                   ((v:V) = (a:V) \/ (v:V) = (c:V))) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SET_RULE (parse_term "{a,b} = {v} <=> a = b /\\ a = v")]),6,11,9,8,14,31,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,11,9,8,14,31,39;
            (!(v':V).
                 (v':V) = (a:V) \/ (v':V) = (b:V)
                 ==> (v':V) IN
                     (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if {(a:V), (b:V)} = {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) = (a:V) \/ (v:V) = (b:V)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b:V = a")),6,11,9,8,14,22,30;
            (!(v':V).
                 (v':V) IN {(a:V), (b:V)}
                 ==> (v':V) IN
                     (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if {(a:V), (b:V)} = {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) IN {(a:V), (b:V)}
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),6,11,9,8,14,40;
            (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
            (G:(E->bool)#(V->bool)#(E->V->bool))
            (e:E) =
            {(a:V), (b:V)}
            ==> (!(v':V).
                     (v':V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e:E)
                     ==> (v':V) IN
                         (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (e:E) =
                    {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,11,9,8,14,41;
            (!(v':V).
                 (v':V) IN
                 (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                 ==> (v':V) IN
                     (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (e:E) =
                    {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [connects]))),6,11,10,9,8,14,42;
            (!(v':V).
                 (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                 (e:E) IN
                 (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool)) /\
                 (v':V) IN
                 (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                 ==> (v':V) IN
                     (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
            ==> (ODD:num->bool)
                (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                    (e:E) =
                    {(v:V)}
                 then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                      (v:V) +
                      2
                 else if (v:V) IN
                         (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                         (G:(E->bool)#(V->bool)#(E->V->bool))
                         (e:E)
                      then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V) +
                           1
                      else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                            (e:E)
                           (G:(E->bool)#(V->bool)#(E->V->bool)))
                           (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,11,10,9,8,14,43;
            (ODD:num->bool)
            (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                (e:E) =
                {(v:V)}
             then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                  ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                   (e:E)
                  (G:(E->bool)#(V->bool)#(E->V->bool)))
                  (v:V) +
                  2
             else if (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e:E)
                  then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V) +
                       1
                  else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V)) =
            (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [45] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "G:(E->bool)#(V->bool)#(E->V->bool)"; parse_term "e:E"]
     TERMINI_IN_VERTICES)),6,11,10,9,8,14,44;
            (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
            (G:(E->bool)#(V->bool)#(E->V->bool))
            (v:V) =
            (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                (e:E) =
                {(v:V)}
             then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                  ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                   (e:E)
                  (G:(E->bool)#(V->bool)#(E->V->bool)))
                  (v:V) +
                  2
             else if (v:V) IN
                     (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e:E)
                  then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V) +
                       1
                  else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V))
            ==> (ODD:num->bool)
                ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,11,10,9,8,14,45;
            ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
             (locally_finite:(E->bool)#(V->bool)#(E->V->bool)->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool)) /\
             (e:E) IN
             (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
             (G:(E->bool)#(V->bool)#(E->V->bool))
             ==> (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                 (v:V) =
                 (if (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                     (e:E) =
                     {(v:V)}
                  then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                        (e:E)
                       (G:(E->bool)#(V->bool)#(E->V->bool)))
                       (v:V) +
                       2
                  else if (v:V) IN
                          (termini:(E->bool)#(V->bool)#(E->V->bool)->E->V->bool)
                          (G:(E->bool)#(V->bool)#(E->V->bool))
                          (e:E)
                       then (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                            ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                             (e:E)
                            (G:(E->bool)#(V->bool)#(E->V->bool)))
                            (v:V) +
                            1
                       else (degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                            ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                             (e:E)
                            (G:(E->bool)#(V->bool)#(E->V->bool)))
                            (v:V)))
            ==> (ODD:num->bool)
                ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                 (G:(E->bool)#(V->bool)#(E->V->bool))
                (v:V)) =
                (~((a:V) = (c:V)) /\ ((v:V) = (a:V) \/ (v:V) = (c:V))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,11,10,9,8,14,21,46;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "G:(E->bool)#(V->bool)#(E->V->bool)";
     parse_term "e:E";
     parse_term "v:V"] DEGREE_DELETE_EDGE)),6,11,10,9,8,14,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,11,10,9,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:V")),6,11,10,9,8,12;
      (e:E) IN
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      (e:E)
      ((a:V),(b:V)) /\
      (FINITE:(E->bool)->bool)
      ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))) /\
      (!(v:V).
           (v:V) IN
           (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))
           ==> (ODD:num->bool)
               ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                (G:(E->bool)#(V->bool)#(E->V->bool)))
               (v:V)) =
               (~((b:V) = (c:V)) /\ ((v:V) = (b:V) \/ (v:V) = (c:V))))
      ==> (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((a:V) = (c:V)) /\
                    ((v:V) = (a:V) \/ (v:V) = (c:V)))) [48]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GRAPH_DELETE_EDGE]),6,48;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),5;
  !(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V) (b:V) 
      (c:V) (e:E).
      (e:E) IN
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      (e:E)
      ((a:V),(b:V)) /\
      ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
        (e:E)
       (G:(E->bool)#(V->bool)#(E->V->bool)))
       ==> (FINITE:(E->bool)->bool)
           ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))) /\
           (!(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (ODD:num->bool)
                    ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                      (e:E)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
                    (v:V)) =
                    (~((b:V) = (c:V)) /\
                     ((v:V) = (b:V) \/ (v:V) = (c:V)))))
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((a:V) = (c:V)) /\
                    ((v:V) = (a:V) \/ (v:V) = (c:V)))) [49]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
  !(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V) (b:V) 
      (c:V) (e:E) (es:(E)list).
      (e:E) IN
      (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool)) /\
      (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
      (G:(E->bool)#(V->bool)#(E->V->bool))
      (e:E)
      ((a:V),(b:V)) /\
      ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
       ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
        (e:E)
       (G:(E->bool)#(V->bool)#(E->V->bool)))
       ==> (FINITE:(E->bool)->bool)
           ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
            (e:E)
           (G:(E->bool)#(V->bool)#(E->V->bool)))) /\
           (!(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                 (e:E)
                (G:(E->bool)#(V->bool)#(E->V->bool)))
                ==> (ODD:num->bool)
                    ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                      (e:E)
                     (G:(E->bool)#(V->bool)#(E->V->bool)))
                    (v:V)) =
                    (~((FST:V#V->V) ((b:V),(c:V)) =
                       (SND:V#V->V) ((b:V),(c:V))) /\
                     ((v:V) = (FST:V#V->V) ((b:V),(c:V)) \/
                      (v:V) = (SND:V#V->V) ((b:V),(c:V))))))
      ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))
      ==> (FINITE:(E->bool)->bool)
          ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
          (G:(E->bool)#(V->bool)#(E->V->bool))) /\
          (!(v:V).
               (v:V) IN
               (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
               (G:(E->bool)#(V->bool)#(E->V->bool))
               ==> (ODD:num->bool)
                   ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                    (G:(E->bool)#(V->bool)#(E->V->bool))
                   (v:V)) =
                   (~((FST:V#V->V) ((a:V),(c:V)) =
                      (SND:V#V->V) ((a:V),(c:V))) /\
                    ((v:V) = (FST:V#V->V) ((a:V),(c:V)) \/
                     (v:V) = (SND:V#V->V) ((a:V),(c:V))))) [50]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GRAPH_DELETE_EDGE; FINITE_DELETE; DELETE_EDGE_CLAUSES]),49;
  (!(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V).
       (a:V) IN
       (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
       (G:(E->bool)#(V->bool)#(E->V->bool)) /\
       (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
       (G:(E->bool)#(V->bool)#(E->V->bool)) =
       {}
       ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))
       ==> (FINITE:(E->bool)->bool)
           ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))) /\
           (!(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (ODD:num->bool)
                    ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                    (v:V)) =
                    (~((FST:V#V->V) ((a:V),(a:V)) =
                       (SND:V#V->V) ((a:V),(a:V))) /\
                     ((v:V) = (FST:V#V->V) ((a:V),(a:V)) \/
                      (v:V) = (SND:V#V->V) ((a:V),(a:V)))))) /\
  (!(G:(E->bool)#(V->bool)#(E->V->bool)) (a:V) (b:V) 
       (c:V) (e:E) (es:(E)list).
       (e:E) IN
       (edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
       (G:(E->bool)#(V->bool)#(E->V->bool)) /\
       (connects:(E->bool)#(V->bool)#(E->V->bool)->E->V#V->bool)
       (G:(E->bool)#(V->bool)#(E->V->bool))
       (e:E)
       ((a:V),(b:V)) /\
       ((graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
        ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
         (e:E)
        (G:(E->bool)#(V->bool)#(E->V->bool)))
        ==> (FINITE:(E->bool)->bool)
            ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
            ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
             (e:E)
            (G:(E->bool)#(V->bool)#(E->V->bool)))) /\
            (!(v:V).
                 (v:V) IN
                 (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                 ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                  (e:E)
                 (G:(E->bool)#(V->bool)#(E->V->bool)))
                 ==> (ODD:num->bool)
                     ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                      ((delete_edge:E->(E->bool)#(V->bool)#(E->V->bool)->(E->bool)#(V->bool)#(E->V->bool))
                       (e:E)
                      (G:(E->bool)#(V->bool)#(E->V->bool)))
                     (v:V)) =
                     (~((FST:V#V->V) ((b:V),(c:V)) =
                        (SND:V#V->V) ((b:V),(c:V))) /\
                      ((v:V) = (FST:V#V->V) ((b:V),(c:V)) \/
                       (v:V) = (SND:V#V->V) ((b:V),(c:V))))))
       ==> (graph:(E->bool)#(V->bool)#(E->V->bool)->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))
       ==> (FINITE:(E->bool)->bool)
           ((edges:(E->bool)#(V->bool)#(E->V->bool)->E->bool)
           (G:(E->bool)#(V->bool)#(E->V->bool))) /\
           (!(v:V).
                (v:V) IN
                (vertices:(E->bool)#(V->bool)#(E->V->bool)->V->bool)
                (G:(E->bool)#(V->bool)#(E->V->bool))
                ==> (ODD:num->bool)
                    ((degree:(E->bool)#(V->bool)#(E->V->bool)->V->num)
                     (G:(E->bool)#(V->bool)#(E->V->bool))
                    (v:V)) =
                    (~((FST:V#V->V) ((a:V),(c:V)) =
                       (SND:V#V->V) ((a:V),(c:V))) /\
                     ((v:V) = (FST:V#V->V) ((a:V),(c:V)) \/
                      (v:V) = (SND:V#V->V) ((a:V),(c:V)))))) [51]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,50;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC eulerian_INDUCT),51;
|miz}));;

let EULERIAN_ODD = Miz3_inline.prove
 (`!G es a b.
        graph G /\ eulerian G es (a,b)
        ==> !v. v IN vertices G
                ==> (ODD(degree G v) <=> ~(a = b) /\ (v = a \/ v = b))`,
  ("@binding:100/konigsberg.ml:174:4:EULERIAN_ODD:0", {miz|!(G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) 
    (es:(?143989)list) (a:?144030) (b:?144030).
    (graph:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->bool)
    (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) /\
    (eulerian:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->(?143989)list->?144030#?144030->bool)
    (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
    (es:(?143989)list)
    ((a:?144030),(b:?144030))
    ==> (!(v:?144030).
             (v:?144030) IN
             (vertices:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->bool)
             (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
             ==> (ODD:num->bool)
                 ((degree:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->num)
                  (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                 (v:?144030)) =
                 (~((a:?144030) = (b:?144030)) /\
                  ((v:?144030) = (a:?144030) \/
                   (v:?144030) = (b:?144030)))) [1]
proof
  !(es:(?143989)list) (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) 
      (a:?144030) (b:?144030).
      (graph:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->bool)
      (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) /\
      (eulerian:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->(?143989)list->?144030#?144030->bool)
      (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
      (es:(?143989)list)
      ((a:?144030),(b:?144030))
      ==> (!(v:?144030).
               (v:?144030) IN
               (vertices:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->bool)
               (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
               ==> (ODD:num->bool)
                   ((degree:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->num)
                    (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                   (v:?144030)) =
                   (~((a:?144030) = (b:?144030)) /\
                    ((v:?144030) = (a:?144030) \/
                     (v:?144030) = (b:?144030)))) [2]
  proof
    let es be (?143989)list;
    let G be (?143989->bool)#(?144030->bool)#(?143989->?144030->bool);
    let a b be ?144030;
    (graph:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->bool)
    (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
    ==> (eulerian:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->(?143989)list->?144030#?144030->bool)
        (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
        (es:(?143989)list)
        ((a:?144030),(b:?144030))
    ==> (!(v:?144030).
             (v:?144030) IN
             (vertices:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->bool)
             (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
             ==> (ODD:num->bool)
                 ((degree:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->num)
                  (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                 (v:?144030)) =
                 (~((a:?144030) = (b:?144030)) /\
                  ((v:?144030) = (a:?144030) \/
                   (v:?144030) = (b:?144030)))) [3]
    proof
      assume (graph:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->bool)
             (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)) [4];
      ((graph:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->bool)
       (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
       ==> (FINITE:(?143989->bool)->bool)
           ((edges:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?143989->bool)
           (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))) /\
           (!(v:?144030).
                (v:?144030) IN
                (vertices:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->bool)
                (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                ==> (ODD:num->bool)
                    ((degree:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->num)
                     (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                    (v:?144030)) =
                    (~((FST:?144030#?144030->?144030)
                       ((a:?144030),(b:?144030)) =
                       (SND:?144030#?144030->?144030)
                       ((a:?144030),(b:?144030))) /\
                     ((v:?144030) =
                      (FST:?144030#?144030->?144030)
                      ((a:?144030),(b:?144030)) \/
                      (v:?144030) =
                      (SND:?144030#?144030->?144030)
                      ((a:?144030),(b:?144030))))))
      ==> (!(v:?144030).
               (v:?144030) IN
               (vertices:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->bool)
               (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
               ==> (ODD:num->bool)
                   ((degree:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool)->?144030->num)
                    (G:(?143989->bool)#(?144030->bool)#(?143989->?144030->bool))
                   (v:?144030)) =
                   (~((a:?144030) = (b:?144030)) /\
                    ((v:?144030) = (a:?144030) \/
                     (v:?144030) = (b:?144030)))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FST; SND]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP EULERIAN_ODD_LEMMA))),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
  ("@binding:100/konigsberg.ml:187:4:KOENIGSBERG:0", {miz|!(G:(num->bool)#(num->bool)#(num->num->bool)).
    (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool)) =
    {0, 1, 2, 3} /\
    (edges:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool)) =
    {10, 20, 30, 40, 50, 60, 70} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    10 =
    {0, 1} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    20 =
    {0, 2} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    30 =
    {0, 3} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    40 =
    {1, 2} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    50 =
    {1, 2} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    60 =
    {2, 3} /\
    (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
    (G:(num->bool)#(num->bool)#(num->num->bool))
    70 =
    {2, 3}
    ==> ~(?(es:(num)list) (a:num) (b:num).
              (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
              (G:(num->bool)#(num->bool)#(num->num->bool))
              (es:(num)list)
              ((a:num),(b:num))) [1]
proof
  let G be (num->bool)#(num->bool)#(num->num->bool);
  (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
  (G:(num->bool)#(num->bool)#(num->num->bool))
  70 =
  {2, 3}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      60 =
      {2, 3}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      50 =
      {1, 2}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      40 =
      {1, 2}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      30 =
      {0, 3}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      20 =
      {0, 2}
  ==> (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      10 =
      {0, 1}
  ==> (edges:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool)) =
      {10, 20, 30, 40, 50, 60, 70}
  ==> (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool)) =
      {0, 1, 2, 3}
  ==> ~(?(es:(num)list) (a:num) (b:num).
            (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
            (G:(num->bool)#(num->bool)#(num->num->bool))
            (es:(num)list)
            ((a:num),(b:num))) [2]
  proof
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           70 =
           {2, 3} [3];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           60 =
           {2, 3} [4];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           50 =
           {1, 2} [5];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           40 =
           {1, 2} [6];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           30 =
           {0, 3} [7];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           20 =
           {0, 2} [8];
    assume (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           10 =
           {0, 1} [9];
    assume (edges:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool)) =
           {10, 20, 30, 40, 50, 60, 70} [10];
    assume (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool)) =
           {0, 1, 2, 3} [11];
    !(es:(num)list) (a:num) (b:num).
        ((graph:(num->bool)#(num->bool)#(num->num->bool)->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool)) /\
         (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool))
         (es:(num)list)
         ((a:num),(b:num))
         ==> (!(v:num).
                  (v:num) IN
                  (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
                  (G:(num->bool)#(num->bool)#(num->num->bool))
                  ==> (ODD:num->bool)
                      ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                       (G:(num->bool)#(num->bool)#(num->num->bool))
                      (v:num)) =
                      (~((a:num) = (b:num)) /\
                       ((v:num) = (a:num) \/ (v:num) = (b:num)))))
        ==> ~(eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
             (G:(num->bool)#(num->bool)#(num->num->bool))
             (es:(num)list)
             ((a:num),(b:num)) [12]
    proof
      let es be (num)list;
      let a b be num;
      (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
      (G:(num->bool)#(num->bool)#(num->num->bool))
      (es:(num)list)
      ((a:num),(b:num))
      ==> ((graph:(num->bool)#(num->bool)#(num->num->bool)->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool)) /\
           (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
           (G:(num->bool)#(num->bool)#(num->num->bool))
           (es:(num)list)
           ((a:num),(b:num))
           ==> (!(v:num).
                    (v:num) IN
                    (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    ==> (ODD:num->bool)
                        ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                         (G:(num->bool)#(num->bool)#(num->num->bool))
                        (v:num)) =
                        (~((a:num) = (b:num)) /\
                         ((v:num) = (a:num) \/ (v:num) = (b:num)))))
      ==> (F:bool) [13]
      proof
        assume (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
               (G:(num->bool)#(num->bool)#(num->num->bool))
               (es:(num)list)
               ((a:num),(b:num)) [14];
        !(e:num).
            (e:num) IN {10, 20, 30, 40, 50, 60, 70}
            ==> (?(a:num) (b:num).
                     (a:num) IN {0, 1, 2, 3} /\
                     (b:num) IN {0, 1, 2, 3} /\
                     (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                     (G:(num->bool)#(num->bool)#(num->num->bool))
                     (e:num) =
                     {(a:num), (b:num)}) [15]
        proof
          let e be num;
          (e:num) = 10
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [16]
          proof
            assume (e:num) = 10 [17];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (0 = (a:num) /\ 1 = (b:num) \/
                 0 = (b:num) /\ 1 = (a:num)) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,17,18;
          (e:num) = 20
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [19]
          proof
            assume (e:num) = 20 [20];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (0 = (a:num) /\ 2 = (b:num) \/
                 0 = (b:num) /\ 2 = (a:num)) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,20,21;
          (e:num) = 30
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [22]
          proof
            assume (e:num) = 30 [23];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (0 = (a:num) /\ 3 = (b:num) \/
                 0 = (b:num) /\ 3 = (a:num)) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,23,24;
          (e:num) = 40
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [25]
          proof
            assume (e:num) = 40 [26];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (1 = (a:num) /\ 2 = (b:num) \/
                 1 = (b:num) /\ 2 = (a:num)) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,26,27;
          (e:num) = 50
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [28]
          proof
            assume (e:num) = 50 [29];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (1 = (a:num) /\ 2 = (b:num) \/
                 1 = (b:num) /\ 2 = (a:num)) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,29,30;
          (e:num) = 60
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [31]
          proof
            assume (e:num) = 60 [32];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (2 = (a:num) /\ 3 = (b:num) \/
                 2 = (b:num) /\ 3 = (a:num)) [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,32,33;
          (e:num) = 70
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [34]
          proof
            assume (e:num) = 70 [35];
            ?(a:num) (b:num).
                ((a:num) = 0 \/
                 (a:num) = 1 \/
                 (a:num) = 2 \/
                 (a:num) = 3) /\
                ((b:num) = 0 \/
                 (b:num) = 1 \/
                 (b:num) = 2 \/
                 (b:num) = 3) /\
                (2 = (a:num) /\ 3 = (b:num) \/
                 2 = (b:num) /\ 3 = (a:num)) [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),11,10,9,8,7,6,5,4,3,14,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term "{a,b} = {x,y} <=> a = x /\\ b = y \\/ a = y /\\ b = x")]),11,10,9,8,7,6,5,4,3,14,35,36;
          (e:num) = 10 \/
          (e:num) = 20 \/
          (e:num) = 30 \/
          (e:num) = 40 \/
          (e:num) = 50 \/
          (e:num) = 60 \/
          (e:num) = 70
          ==> (?(a:num) (b:num).
                   ((a:num) = 0 \/
                    (a:num) = 1 \/
                    (a:num) = 2 \/
                    (a:num) = 3) /\
                   ((b:num) = 0 \/
                    (b:num) = 1 \/
                    (b:num) = 2 \/
                    (b:num) = 3) /\
                   (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                   (e:num) =
                   {(a:num), (b:num)}) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 7 (STRIP_TAC),11,10,9,8,7,6,5,4,3,14,16,19,22,25,28,31,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),11,10,9,8,7,6,5,4,3,14,37;
        (graph:(num->bool)#(num->bool)#(num->num->bool)->bool)
        (G:(num->bool)#(num->bool)#(num->num->bool)) /\
        (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
        (G:(num->bool)#(num->bool)#(num->num->bool))
        (es:(num)list)
        ((a:num),(b:num)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [graph]),11,10,9,8,7,6,5,4,3,14,15;
        ~((a:num) = (b:num)) /\ (3 = (a:num) \/ 3 = (b:num))
        ==> ~((a:num) = (b:num)) /\ (2 = (a:num) \/ 2 = (b:num))
        ==> ~((a:num) = (b:num)) /\ (1 = (a:num) \/ 1 = (b:num))
        ==> ~(~((a:num) = (b:num)) /\ (0 = (a:num) \/ 0 = (b:num))) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),11,10,9,8,7,6,5,4,3,14;
        (3 = 0
         ==> (ODD:num->bool)
             ((if 0 = 1 then 2 else 1) +
              (if 0 = 2 then 2 else 1) +
              (if 0 = 3 then 2 else 1) +
              0) =
             (~((a:num) = (b:num)) /\ (0 = (a:num) \/ 0 = (b:num)))) /\
        (3 = 1
         ==> (ODD:num->bool)
             ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
              (if 1 = 2 then 2 else 1) +
              (if 1 = 2 then 2 else 1) +
              0) =
             (~((a:num) = (b:num)) /\ (1 = (a:num) \/ 1 = (b:num)))) /\
        (3 = 2
         ==> (ODD:num->bool)
             ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
              (if 2 = 1 /\ 1 = 2 then 2 else 1) +
              (if 2 = 1 /\ 1 = 2 then 2 else 1) +
              (if 2 = 3 then 2 else 1) +
              (if 2 = 3 then 2 else 1) +
              0) =
             (~((a:num) = (b:num)) /\ (2 = (a:num) \/ 2 = (b:num)))) /\
        (3 = 3
         ==> (ODD:num->bool)
             ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
              (if 3 = 2 /\ 2 = 3 then 2 else 1) +
              (if 3 = 2 /\ 2 = 3 then 2 else 1) +
              0) =
             (~((a:num) = (b:num)) /\ (3 = (a:num) \/ 3 = (b:num))))
        ==> (2 = 0
             ==> (ODD:num->bool)
                 ((if 0 = 1 then 2 else 1) +
                  (if 0 = 2 then 2 else 1) +
                  (if 0 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (0 = (a:num) \/ 0 = (b:num)))) /\
            (2 = 1
             ==> (ODD:num->bool)
                 ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (1 = (a:num) \/ 1 = (b:num)))) /\
            (2 = 2
             ==> (ODD:num->bool)
                 ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (2 = (a:num) \/ 2 = (b:num)))) /\
            (2 = 3
             ==> (ODD:num->bool)
                 ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (3 = (a:num) \/ 3 = (b:num))))
        ==> (1 = 0
             ==> (ODD:num->bool)
                 ((if 0 = 1 then 2 else 1) +
                  (if 0 = 2 then 2 else 1) +
                  (if 0 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (0 = (a:num) \/ 0 = (b:num)))) /\
            (1 = 1
             ==> (ODD:num->bool)
                 ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (1 = (a:num) \/ 1 = (b:num)))) /\
            (1 = 2
             ==> (ODD:num->bool)
                 ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (2 = (a:num) \/ 2 = (b:num)))) /\
            (1 = 3
             ==> (ODD:num->bool)
                 ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (3 = (a:num) \/ 3 = (b:num))))
        ==> (0 = 0
             ==> (ODD:num->bool)
                 ((if 0 = 1 then 2 else 1) +
                  (if 0 = 2 then 2 else 1) +
                  (if 0 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (0 = (a:num) \/ 0 = (b:num)))) /\
            (0 = 1
             ==> (ODD:num->bool)
                 ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  (if 1 = 2 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (1 = (a:num) \/ 1 = (b:num)))) /\
            (0 = 2
             ==> (ODD:num->bool)
                 ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  (if 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (2 = (a:num) \/ 2 = (b:num)))) /\
            (0 = 3
             ==> (ODD:num->bool)
                 ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                  0) =
                 (~((a:num) = (b:num)) /\ (3 = (a:num) \/ 3 = (b:num))))
        ==> (F:bool) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH]),11,10,9,8,7,6,5,4,3,14,39;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((if 0 = 1 then 2 else 1) +
                    (if 0 = 2 then 2 else 1) +
                    (if 0 = 3 then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((if 1 = 0 /\ 0 = 1 then 2 else 1) +
                    (if 1 = 2 then 2 else 1) +
                    (if 1 = 2 then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((if 2 = 0 /\ 0 = 2 then 2 else 1) +
                    (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                    (if 2 = 1 /\ 1 = 2 then 2 else 1) +
                    (if 2 = 3 then 2 else 1) +
                    (if 2 = 3 then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((if 3 = 0 /\ 0 = 3 then 2 else 1) +
                    (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                    (if 3 = 2 /\ 2 = 3 then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [41] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (then_
          (then_ (MP_TAC (SPEC (parse_term "0") th))
             (MP_TAC (SPEC (parse_term "1") th)))
          (MP_TAC (SPEC (parse_term "2") th)))
       (MP_TAC (SPEC (parse_term "3") th)))),11,10,9,8,7,6,5,4,3,14,40;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((if {0, 1} = {0} then 2 else 1) +
                    (if {0, 2} = {0} then 2 else 1) +
                    (if {0, 3} = {0} then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((if {0, 1} = {1} then 2 else 1) +
                    (if {1, 2} = {1} then 2 else 1) +
                    (if {1, 2} = {1} then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((if {0, 2} = {2} then 2 else 1) +
                    (if {1, 2} = {2} then 2 else 1) +
                    (if {1, 2} = {2} then 2 else 1) +
                    (if {2, 3} = {2} then 2 else 1) +
                    (if {2, 3} = {2} then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((if {0, 3} = {3} then 2 else 1) +
                    (if {2, 3} = {3} then 2 else 1) +
                    (if {2, 3} = {3} then 2 else 1) +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{a,b} = {x} <=> x = a /\\ a = b")]),11,10,9,8,7,6,5,4,3,14,41;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    0
                    10 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    0
                    20 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    0
                    30 +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    1
                    10 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    1
                    40 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    1
                    50 +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    2
                    20 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    2
                    40 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    2
                    50 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    2
                    60 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    2
                    70 +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    3
                    30 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    3
                    60 +
                    (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                    3
                    70 +
                    0) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [localdegree; IN_INSERT; NOT_IN_EMPTY; ARITH]),11,10,9,8,7,6,5,4,3,14,42;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   (if 10 IN {20, 30}
                    then if 20 IN {30}
                         then if 30 IN {}
                              then 0
                              else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                   (G:(num->bool)#(num->bool)#(num->num->bool))
                                   0
                                   30 +
                                   0
                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                              (G:(num->bool)#(num->bool)#(num->num->bool))
                              0
                              20 +
                              (if 30 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    0
                                    30 +
                                    0)
                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                         (G:(num->bool)#(num->bool)#(num->num->bool))
                         0
                         10 +
                         (if 20 IN {30}
                          then if 30 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    0
                                    30 +
                                    0
                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               0
                               20 +
                               (if 30 IN {}
                                then 0
                                else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                     (G:(num->bool)#(num->bool)#(num->num->bool))
                                     0
                                     30 +
                                     0))) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   (if 10 IN {40, 50}
                    then if 40 IN {50}
                         then if 50 IN {}
                              then 0
                              else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                   (G:(num->bool)#(num->bool)#(num->num->bool))
                                   1
                                   50 +
                                   0
                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                              (G:(num->bool)#(num->bool)#(num->num->bool))
                              1
                              40 +
                              (if 50 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    1
                                    50 +
                                    0)
                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                         (G:(num->bool)#(num->bool)#(num->num->bool))
                         1
                         10 +
                         (if 40 IN {50}
                          then if 50 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    1
                                    50 +
                                    0
                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               1
                               40 +
                               (if 50 IN {}
                                then 0
                                else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                     (G:(num->bool)#(num->bool)#(num->num->bool))
                                     1
                                     50 +
                                     0))) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   (if 20 IN {40, 50, 60, 70}
                    then if 40 IN {50, 60, 70}
                         then if 50 IN {60, 70}
                              then if 60 IN {70}
                                   then if 70 IN {}
                                        then 0
                                        else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                             (G:(num->bool)#(num->bool)#(num->num->bool))
                                             2
                                             70 +
                                             0
                                   else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        2
                                        60 +
                                        (if 70 IN {}
                                         then 0
                                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                              (G:(num->bool)#(num->bool)#(num->num->bool))
                                              2
                                              70 +
                                              0)
                              else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                   (G:(num->bool)#(num->bool)#(num->num->bool))
                                   2
                                   50 +
                                   (if 60 IN {70}
                                    then if 70 IN {}
                                         then 0
                                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                              (G:(num->bool)#(num->bool)#(num->num->bool))
                                              2
                                              70 +
                                              0
                                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                         (G:(num->bool)#(num->bool)#(num->num->bool))
                                         2
                                         60 +
                                         (if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0))
                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                              (G:(num->bool)#(num->bool)#(num->num->bool))
                              2
                              40 +
                              (if 50 IN {60, 70}
                               then if 60 IN {70}
                                    then if 70 IN {}
                                         then 0
                                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                              (G:(num->bool)#(num->bool)#(num->num->bool))
                                              2
                                              70 +
                                              0
                                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                         (G:(num->bool)#(num->bool)#(num->num->bool))
                                         2
                                         60 +
                                         (if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0)
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    2
                                    50 +
                                    (if 60 IN {70}
                                     then if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0
                                     else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                          (G:(num->bool)#(num->bool)#(num->num->bool))
                                          2
                                          60 +
                                          (if 70 IN {}
                                           then 0
                                           else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                                (G:(num->bool)#(num->bool)#(num->num->bool))
                                                2
                                                70 +
                                                0)))
                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                         (G:(num->bool)#(num->bool)#(num->num->bool))
                         2
                         20 +
                         (if 40 IN {50, 60, 70}
                          then if 50 IN {60, 70}
                               then if 60 IN {70}
                                    then if 70 IN {}
                                         then 0
                                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                              (G:(num->bool)#(num->bool)#(num->num->bool))
                                              2
                                              70 +
                                              0
                                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                         (G:(num->bool)#(num->bool)#(num->num->bool))
                                         2
                                         60 +
                                         (if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0)
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    2
                                    50 +
                                    (if 60 IN {70}
                                     then if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0
                                     else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                          (G:(num->bool)#(num->bool)#(num->num->bool))
                                          2
                                          60 +
                                          (if 70 IN {}
                                           then 0
                                           else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                                (G:(num->bool)#(num->bool)#(num->num->bool))
                                                2
                                                70 +
                                                0))
                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               2
                               40 +
                               (if 50 IN {60, 70}
                                then if 60 IN {70}
                                     then if 70 IN {}
                                          then 0
                                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                               (G:(num->bool)#(num->bool)#(num->num->bool))
                                               2
                                               70 +
                                               0
                                     else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                          (G:(num->bool)#(num->bool)#(num->num->bool))
                                          2
                                          60 +
                                          (if 70 IN {}
                                           then 0
                                           else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                                (G:(num->bool)#(num->bool)#(num->num->bool))
                                                2
                                                70 +
                                                0)
                                else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                     (G:(num->bool)#(num->bool)#(num->num->bool))
                                     2
                                     50 +
                                     (if 60 IN {70}
                                      then if 70 IN {}
                                           then 0
                                           else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                                (G:(num->bool)#(num->bool)#(num->num->bool))
                                                2
                                                70 +
                                                0
                                      else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                           (G:(num->bool)#(num->bool)#(num->num->bool))
                                           2
                                           60 +
                                           (if 70 IN {}
                                            then 0
                                            else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                                 (G:(num->bool)#(num->bool)#(num->num->bool))
                                                 2
                                                 70 +
                                                 0))))) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   (if 30 IN {60, 70}
                    then if 60 IN {70}
                         then if 70 IN {}
                              then 0
                              else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                   (G:(num->bool)#(num->bool)#(num->num->bool))
                                   3
                                   70 +
                                   0
                         else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                              (G:(num->bool)#(num->bool)#(num->num->bool))
                              3
                              60 +
                              (if 70 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    3
                                    70 +
                                    0)
                    else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                         (G:(num->bool)#(num->bool)#(num->num->bool))
                         3
                         30 +
                         (if 60 IN {70}
                          then if 70 IN {}
                               then 0
                               else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                    (G:(num->bool)#(num->bool)#(num->num->bool))
                                    3
                                    70 +
                                    0
                          else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               3
                               60 +
                               (if 70 IN {}
                                then 0
                                else (localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                                     (G:(num->bool)#(num->bool)#(num->num->bool))
                                     3
                                     70 +
                                     0))) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH]),11,10,9,8,7,6,5,4,3,14,43;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num) {10, 20, 30}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num) {10, 40, 50}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {20, 40, 50, 60, 70}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num) {30, 60, 70}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),11,10,9,8,7,6,5,4,3,14,44;
        (((~) :bool->bool)
         (((!) :(num->bool)->bool)
          (\(v :num).
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               ((((=) :num->num->bool) (v :num))
                ((NUMERAL :num->num) (_0 :num))))
              ((((=) :bool->bool->bool)
                ((ODD :num->bool)
                 (((nsum :(num->bool)->(num->num)->num)
                   ((((INSERT) :num->(num->bool)->num->bool)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((((INSERT) :num->(num->bool)->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v' :num).
                       (((?) :(num->bool)->bool)
                        (\(e :num).
                         ((((SETSPEC :num->bool->num->bool) (v' :num))
                           ((((=) :num->num->bool) (e :num))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))
                          (e :num)))))))))
                  (((localdegree :(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G :(num->bool)#(num->bool)#(num->num->bool)))
                   ((NUMERAL :num->num) (_0 :num))))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (a :num)) (b :num))))
                ((((\/) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (a :num)))
                 ((((=) :num->num->bool)
                   ((NUMERAL :num->num) (_0 :num))) (b :num)))))))
            ((((/\) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((=) :num->num->bool) (v :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((((=) :bool->bool->bool)
                 ((ODD :num->bool)
                  (((nsum :(num->bool)->(num->num)->num)
                    ((((INSERT) :num->(num->bool)->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((((INSERT) :num->(num->bool)->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(e :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((=) :num->num->bool) (e :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))))
                           (e :num)))))))))
                   (((localdegree :(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                     (G :(num->bool)#(num->bool)#(num->num->bool)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (a :num)) (b :num))))
                 ((((\/) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (a :num)))
                  ((((=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (b :num)))))))
             ((((/\) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 ((((=) :num->num->bool) (v :num))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((=) :bool->bool->bool)
                  ((ODD :num->bool)
                   (((nsum :(num->bool)->(num->num)->num)
                     ((((INSERT) :num->(num->bool)->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      ((((INSERT) :num->(num->bool)->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v' :num).
                           (((?) :(num->bool)->bool)
                            (\(e :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v' :num))
                               ((((=) :num->num->bool) (e :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))))))))
                              (e :num)))))))))))
                    (((localdegree :(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                      (G :(num->bool)#(num->bool)#(num->num->bool)))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((/\) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (a :num)) (b :num))))
                  ((((\/) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (a :num)))
                   ((((=) :num->num->bool)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (b :num)))))))
              ((((==>) :bool->bool->bool)
                ((((=) :num->num->bool) (v :num))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((=) :bool->bool->bool)
                 ((ODD :num->bool)
                  (((nsum :(num->bool)->(num->num)->num)
                    ((((INSERT) :num->(num->bool)->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))
                     ((((INSERT) :num->(num->bool)->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v' :num).
                        (((?) :(num->bool)->bool)
                         (\(e :num).
                          ((((SETSPEC :num->bool->num->bool) (v' :num))
                            ((((=) :num->num->bool) (e :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))))))
                           (e :num)))))))))
                   (((localdegree :(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                     (G :(num->bool)#(num->bool)#(num->num->bool)))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (a :num)) (b :num))))
                 ((((\/) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (a :num)))
                  ((((=) :num->num->bool)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :num)))))))))))) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x = a} = {a}")]),11,10,9,8,7,6,5,4,3,14,45;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) = 10 \/
                               (e:num) = 20 \/
                               (e:num) = 30}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) = 10 \/
                               (e:num) = 40 \/
                               (e:num) = 50}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) = 20 \/
                               (e:num) = 40 \/
                               (e:num) = 50 \/
                               (e:num) = 60 \/
                               (e:num) = 70}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) = 30 \/
                               (e:num) = 60 \/
                               (e:num) = 70}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | x = a \\/ P(x)} = a INSERT {x | P(x)}")]),11,10,9,8,7,6,5,4,3,14,46;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(~((e:num) = 10) /\
                                 ~((e:num) = 20) /\
                                 ~((e:num) = 30))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(~((e:num) = 10) /\
                                 ~((e:num) = 40) /\
                                 ~((e:num) = 50))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(~((e:num) = 20) /\
                                 ~((e:num) = 40) /\
                                 ~((e:num) = 50) /\
                                 ~((e:num) = 60) /\
                                 ~((e:num) = 70))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(~((e:num) = 30) /\
                                 ~((e:num) = 60) /\
                                 ~((e:num) = 70))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),11,10,9,8,7,6,5,4,3,14,47;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(((e:num) = 10
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        10)) /\
                                 ((e:num) = 20
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        20)) /\
                                 ((e:num) = 30
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        30)) /\
                                 ((e:num) = 40
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        40)) /\
                                 ((e:num) = 50
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        50)) /\
                                 ((e:num) = 60
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        60)) /\
                                 ((e:num) = 70
                                  ==> ~(0 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        70)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(((e:num) = 10
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        10)) /\
                                 ((e:num) = 20
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        20)) /\
                                 ((e:num) = 30
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        30)) /\
                                 ((e:num) = 40
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        40)) /\
                                 ((e:num) = 50
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        50)) /\
                                 ((e:num) = 60
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        60)) /\
                                 ((e:num) = 70
                                  ==> ~(1 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        70)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(((e:num) = 10
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        10)) /\
                                 ((e:num) = 20
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        20)) /\
                                 ((e:num) = 30
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        30)) /\
                                 ((e:num) = 40
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        40)) /\
                                 ((e:num) = 50
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        50)) /\
                                 ((e:num) = 60
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        60)) /\
                                 ((e:num) = 70
                                  ==> ~(2 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        70)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~(((e:num) = 10
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        10)) /\
                                 ((e:num) = 20
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        20)) /\
                                 ((e:num) = 30
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        30)) /\
                                 ((e:num) = 40
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        40)) /\
                                 ((e:num) = 50
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        50)) /\
                                 ((e:num) = 60
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        60)) /\
                                 ((e:num) = 70
                                  ==> ~(3 IN
                                        (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                        (G:(num->bool)#(num->bool)#(num->num->bool))
                                        70)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH]),11,10,9,8,7,6,5,4,3,14,48;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) = 10 \/
                                 (e:num) = 20 \/
                                 (e:num) = 30 \/
                                 (e:num) = 40 \/
                                 (e:num) = 50 \/
                                 (e:num) = 60 \/
                                 (e:num) = 70
                                 ==> ~(0 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) = 10 \/
                                 (e:num) = 20 \/
                                 (e:num) = 30 \/
                                 (e:num) = 40 \/
                                 (e:num) = 50 \/
                                 (e:num) = 60 \/
                                 (e:num) = 70
                                 ==> ~(1 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) = 10 \/
                                 (e:num) = 20 \/
                                 (e:num) = 30 \/
                                 (e:num) = 40 \/
                                 (e:num) = 50 \/
                                 (e:num) = 60 \/
                                 (e:num) = 70
                                 ==> ~(2 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) = 10 \/
                                 (e:num) = 20 \/
                                 (e:num) = 30 \/
                                 (e:num) = 40 \/
                                 (e:num) = 50 \/
                                 (e:num) = 60 \/
                                 (e:num) = 70
                                 ==> ~(3 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),11,10,9,8,7,6,5,4,3,14,49;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) IN
                                 {10, 20, 30, 40, 50, 60, 70}
                                 ==> ~(0 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) IN
                                 {10, 20, 30, 40, 50, 60, 70}
                                 ==> ~(1 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) IN
                                 {10, 20, 30, 40, 50, 60, 70}
                                 ==> ~(2 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | ~((e:num) IN
                                 {10, 20, 30, 40, 50, 60, 70}
                                 ==> ~(3 IN
                                       (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                                       (G:(num->bool)#(num->bool)#(num->num->bool))
                                       (e:num)))}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),11,10,9,8,7,6,5,4,3,14,50;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) IN {10, 20, 30, 40, 50, 60, 70} /\
                               0 IN
                               (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               (e:num)}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0)) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) IN {10, 20, 30, 40, 50, 60, 70} /\
                               1 IN
                               (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               (e:num)}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1)) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) IN {10, 20, 30, 40, 50, 60, 70} /\
                               2 IN
                               (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               (e:num)}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2)) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((nsum:(num->bool)->(num->num)->num)
                    {(e:num) | (e:num) IN {10, 20, 30, 40, 50, 60, 70} /\
                               3 IN
                               (termini:(num->bool)#(num->bool)#(num->num->bool)->num->num->bool)
                               (G:(num->bool)#(num->bool)#(num->num->bool))
                               (e:num)}
                   ((localdegree:(num->bool)#(num->bool)#(num->num->bool)->num->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3)) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "a IN s /\\ k IN t <=> ~(a IN s ==> ~(k IN t))")]),11,10,9,8,7,6,5,4,3,14,51;
        ~(!(v:num).
              ((v:num) = 0
               ==> (ODD:num->bool)
                   ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   0) =
                   (~((a:num) = (b:num)) /\
                    (0 = (a:num) \/ 0 = (b:num)))) /\
              ((v:num) = 1
               ==> (ODD:num->bool)
                   ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   1) =
                   (~((a:num) = (b:num)) /\
                    (1 = (a:num) \/ 1 = (b:num)))) /\
              ((v:num) = 2
               ==> (ODD:num->bool)
                   ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   2) =
                   (~((a:num) = (b:num)) /\
                    (2 = (a:num) \/ 2 = (b:num)))) /\
              ((v:num) = 3
               ==> (ODD:num->bool)
                   ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                    (G:(num->bool)#(num->bool)#(num->num->bool))
                   3) =
                   (~((a:num) = (b:num)) /\
                    (3 = (a:num) \/ 3 = (b:num))))) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [degree; edges]),11,10,9,8,7,6,5,4,3,14,52;
        ~(!(v:num).
              (v:num) = 0 \/ (v:num) = 1 \/ (v:num) = 2 \/ (v:num) = 3
              ==> (ODD:num->bool)
                  ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                   (G:(num->bool)#(num->bool)#(num->num->bool))
                  (v:num)) =
                  (~((a:num) = (b:num)) /\
                   ((v:num) = (a:num) \/ (v:num) = (b:num)))) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),11,10,9,8,7,6,5,4,3,14,53;
        (!(v:num).
             (v:num) IN
             (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
             (G:(num->bool)#(num->bool)#(num->num->bool))
             ==> (ODD:num->bool)
                 ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                  (G:(num->bool)#(num->bool)#(num->num->bool))
                 (v:num)) =
                 (~((a:num) = (b:num)) /\
                  ((v:num) = (a:num) \/ (v:num) = (b:num))))
        ==> (F:bool) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),11,10,9,8,7,6,5,4,3,14,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),11,10,9,8,7,6,5,4,3,14,38,55;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),11,10,9,8,7,6,5,4,3,13;
    (!(es:(num)list) (a:num) (b:num).
         (graph:(num->bool)#(num->bool)#(num->num->bool)->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool)) /\
         (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool))
         (es:(num)list)
         ((a:num),(b:num))
         ==> (!(v:num).
                  (v:num) IN
                  (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
                  (G:(num->bool)#(num->bool)#(num->num->bool))
                  ==> (ODD:num->bool)
                      ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                       (G:(num->bool)#(num->bool)#(num->num->bool))
                      (v:num)) =
                      (~((a:num) = (b:num)) /\
                       ((v:num) = (a:num) \/ (v:num) = (b:num)))))
    ==> (!(es:(num)list) (a:num) (b:num).
             ~(eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
              (G:(num->bool)#(num->bool)#(num->num->bool))
              (es:(num)list)
              ((a:num),(b:num))) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),11,10,9,8,7,6,5,4,3,12;
    (!(es:(num)list) (a:num) (b:num).
         (graph:(num->bool)#(num->bool)#(num->num->bool)->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool)) /\
         (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
         (G:(num->bool)#(num->bool)#(num->num->bool))
         (es:(num)list)
         ((a:num),(b:num))
         ==> (!(v:num).
                  (v:num) IN
                  (vertices:(num->bool)#(num->bool)#(num->num->bool)->num->bool)
                  (G:(num->bool)#(num->bool)#(num->num->bool))
                  ==> (ODD:num->bool)
                      ((degree:(num->bool)#(num->bool)#(num->num->bool)->num->num)
                       (G:(num->bool)#(num->bool)#(num->num->bool))
                      (v:num)) =
                      (~((a:num) = (b:num)) /\
                       ((v:num) = (a:num) \/ (v:num) = (b:num)))))
    ==> ~(?(es:(num)list) (a:num) (b:num).
              (eulerian:(num->bool)#(num->bool)#(num->num->bool)->(num)list->num#num->bool)
              (G:(num->bool)#(num->bool)#(num->num->bool))
              (es:(num)list)
              ((a:num),(b:num))) [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),11,10,9,8,7,6,5,4,3,56;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "G:(num->bool)#(num->bool)#(num->num->bool)")
     EULERIAN_ODD)),11,10,9,8,7,6,5,4,3,57;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(******

Maybe for completeness I should show the contrary: existence of Eulerian
circuit/walk if we do have the right properties, assuming the graph is
connected; cf:

http://math.arizona.edu/~lagatta/class/fa05/m105/graphtheorynotes.pdf

 *****)

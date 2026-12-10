(* Observe theorem-valued demonstrations which have no OCaml let binding.
   The original expression still runs exactly once in the observed process.
   The ordinary reader and the user-facing source retain the original shape. *)
module Miz3_source_expression = struct
  open Parsetree
  let rule name =
    String.ends_with ~suffix:"_CONV" name || String.ends_with ~suffix:"_RULE" name ||
    String.ends_with ~suffix:"_ARITH" name ||
    List.mem name ["REAL_ARITH";"INT_ARITH";"HOL_BY";"PROVER9";"BITBLAST";
      "GEOM_ARITH";"COMPLEX_ARITH";"LP_ARITH";"PROVE_PRIMEFACT";"PRIME_TEST";
      "INT_COOPER";"MESON";"REAL_RING";"REAL_FIELD";"TAUT";"BDD_TAUT";"BDD_DEFTAUT"]

  let rec call e args = match e.pexp_desc with
    | Pexp_apply(f,more) -> call f (List.map snd more @ args)
    | Pexp_ident {Location.txt=Longident.Lident n;_} -> n,args
    | _ -> "",[]

  let proof_call expression = match call expression [] with
    | "thm",[arg] -> fst (call arg [])="parse_qproof"
    | "time",f::_::_ -> let n,_=call f [] in n="prove" || rule n
    | n,_::_ -> n="prove" || rule n
    | _ -> false

  (* These local lemmas execute once while the outer value is initialized.
     Siblings in a nonrecursive let-group cannot refer to one another.
     Stop before later groups or functions introduce a dynamic environment. *)
  let initial_expression_proofs transform expr =
    match expr.pexp_desc with
    | Pexp_let(Asttypes.Nonrecursive,bindings,body) ->
        let rewrite b = match b.pvb_pat.ppat_desc,call b.pvb_expr [] with
          | Ppat_var _,("prove",[{pexp_desc=Pexp_tuple [_;_];_}])
          | Ppat_var _,("time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
                               {pexp_desc=Pexp_tuple [_;_];_}]) ->
              let loc=b.pvb_expr.pexp_loc in
              let name=Printf.sprintf "__miz3_local_%d" loc.Location.loc_start.Lexing.pos_cnum in
              {b with pvb_expr=transform name loc b.pvb_expr}
          | _ -> b in
        {expr with pexp_desc=Pexp_let(Asttypes.Nonrecursive,List.map rewrite bindings,body)}
    | _ -> expr

  (* A value which syntactically returns a function cannot itself be
     replaced as a theorem. Its initializer proofs have distinct source spans. *)
  let rec returns_function e = match e.pexp_desc with
    | Pexp_fun _ | Pexp_function _ -> true
    | Pexp_constraint(inner,_) -> returns_function inner
    | Pexp_let(_,bs,({pexp_desc=Pexp_ident {Location.txt=Longident.Lident n;_};_})) ->
        List.exists (fun b -> match b.pvb_pat.ppat_desc,b.pvb_expr.pexp_desc with
          | Ppat_var v,(Pexp_fun _ | Pexp_function _) -> v.Location.txt=n
          | _ -> false) bs
    | Pexp_let(_,_,body) -> returns_function body
    | _ -> false

  let initial_local_proofs transform outer = match outer.pvb_pat.ppat_desc with
    | Ppat_var _ -> {outer with pvb_expr=initial_expression_proofs transform outer.pvb_expr}
    | _ -> outer

  let rewrite ?(in_source=fun (_:Location.t) -> true) items = List.map (fun item -> match item.pstr_desc with
    | Pstr_eval(e,attrs) when in_source e.pexp_loc && proof_call e ->
        let loc=e.pexp_loc in
        let p=loc.Location.loc_start in
        let name=Printf.sprintf "__miz3_expression_%d_%d" p.Lexing.pos_lnum
          (p.Lexing.pos_cnum-p.Lexing.pos_bol) in
        let binding=Ast_helper.Vb.mk ~attrs ~loc
          (Ast_helper.Pat.var ~loc (Location.mkloc name loc)) e in
        {item with pstr_desc=Pstr_value(Asttypes.Nonrecursive,[binding])}
    | _ -> item) items
end;;

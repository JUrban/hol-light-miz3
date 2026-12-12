(* Observe theorem-valued demonstrations which have no OCaml let binding.
   The original expression still runs exactly once in the observed process.
   The ordinary reader and the user-facing source retain the original shape. *)
module Miz3_source_expression = struct
  open Parsetree
  let reading_source = ref false

  let read_source input =
    let previous = !reading_source in
    Fun.protect ~finally:(fun () -> reading_source := previous) (fun () ->
      reading_source := true; !Toploop.parse_use_file input)

  let rule name =
    String.ends_with ~suffix:"_CONV" name || String.ends_with ~suffix:"_RULE" name ||
    String.ends_with ~suffix:"_ARITH" name ||
    List.mem name ["EQT_ELIM";"REAL_ARITH";"INT_ARITH";"HOL_BY";"PROVER9";"BITBLAST";
      "GEOM_ARITH";"COMPLEX_ARITH";"LP_ARITH";"PROVE_PRIMEFACT";"PRIME_TEST";
      "INT_COOPER";"MESON";"NUM_RING";"INT_RING";"REAL_RING";"REAL_FIELD";
      "COMPLEX_RING";"COMPLEX_FIELD";"TAUT";"BDD_TAUT";"BDD_DEFTAUT"]

  let rec call e args = match e.pexp_desc with
    | Pexp_apply(f,more) -> call f (List.map snd more @ args)
    | Pexp_ident {Location.txt=Longident.Lident n;_} -> n,args
    | _ -> "",[]

  let proof_call expression = match call expression [] with
    | "thm",[arg] -> fst (call arg [])="parse_qproof"
    | "time",f::_::_ -> let n,_=call f [] in n="prove" || rule n
    | n,_::_ -> n="prove" || n="PROVE" || n="prove_by_refinement" || rule n
    | _ -> false

  module Names = Map.Make(String)
  let local_leaf name = List.hd (List.rev (String.split_on_char '.' name))
  let is_local_name name = String.starts_with ~prefix:"__miz3_local_" (local_leaf name)
  let local_name loc = Printf.sprintf "__miz3_local_%d" loc.Location.loc_start.Lexing.pos_cnum

  let direct_proof expr = match call expr [] with
    | ("prove"|"PROVE"|"prove_by_refinement"),[{pexp_desc=Pexp_tuple [_;_];_}]
    | "time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
              {pexp_desc=Pexp_tuple [_;_];_}] -> true
    | _ -> false

  let eager_tactic ?(preserve_rule_initializers=false) e =
    let theorem_binding b = match b.pvb_pat.ppat_desc with
      | Ppat_var _ -> direct_proof b.pvb_expr ||
                      (preserve_rule_initializers && proof_call b.pvb_expr)
      | _ -> false in
    let rec peel earlier tail = match tail.pexp_desc with
      | Pexp_let(Asttypes.Nonrecursive,bindings,body)
          when List.for_all theorem_binding bindings ->
          peel (List.rev_append bindings earlier) body
      | _ -> if earlier=[] then None else Some(List.rev earlier,tail) in
    match call e [] with
    | "prove",[{pexp_desc=Pexp_tuple [_;tactic];_}] -> peel [] tactic
    | _ -> None

  let quotation expr = match call expr [] with
    | "parse_term",[{pexp_desc=Pexp_constant(Pconst_string _);_}] -> true
    | _ -> false

  let literal_fact expr = match call expr [] with
    | ("TAUT"|"ARITH_RULE"|"REAL_ARITH"|"INT_ARITH"),[q] -> quotation q
    | _ -> false

  (* Keep literal arithmetic premises in the scope used by the importer.
     The original proof starts at the final prove call, after those premises. *)
  let rec local_proof_body scope e = match e.pexp_desc with
    | Pexp_let(Asttypes.Nonrecursive,[b],body) when literal_fact b.pvb_expr ->
        (match b.pvb_pat.ppat_desc with
         | Ppat_var n when not (Names.mem n.Location.txt scope) -> local_proof_body scope body
         | _ -> None)
    | _ -> if direct_proof e then Some e else None

  let pattern_bindings pattern =
    let names=ref [] and local_module=ref false and base=Ast_iterator.default_iterator in
    let pat self p =
      (match p.ppat_desc with
       | Ppat_var n | Ppat_alias(_,n) -> names:=n.Location.txt :: !names
       | Ppat_unpack _ -> local_module:=true
       | _ -> ());
      base.pat self p in
    let iter={base with pat} in iter.pat iter pattern; !names,!local_module

  type local_dependency = Proof of Location.t | Closed_expression of expression
  type local_value = Dependency of local_dependency | Prover of expression * expression * expression

  let rec record_quotations scope pattern value =
    match pattern.ppat_desc,value.pexp_desc with
    | Ppat_var name,_ when quotation value ->
        Names.add name.Location.txt (Some(Dependency(Closed_expression value))) scope
    | Ppat_tuple patterns,Pexp_tuple values when List.length patterns=List.length values ->
        List.fold_left2 record_quotations scope patterns values
    | _ -> scope

  (* Walk eager let initializers only. A local name used by a proof must
     resolve to an earlier observed proof or a closed initializer we can
     reconstruct. Do not resolve an unsupported local against the toplevel. *)
  let local_dependencies scope rhs =
    if Names.is_empty scope then Some [] else
    let used=ref Names.empty and supported=ref true in
    let base=Ast_iterator.default_iterator in
    let expr self e =
      (match e.pexp_desc with
       | Pexp_ident {Location.txt=Longident.Lident n;_} ->
           (match Names.find_opt n scope with
            | Some(Some(Dependency value)) -> used:=Names.add n value !used
            | Some _ -> supported:=false
            | None -> ())
       | _ -> ());
      if !supported then base.expr self e in
    let iter={base with expr} in iter.expr iter rhs;
    if !supported then Some(Names.bindings !used) else None

  let rec tactic_annotation typ = match typ.ptyp_desc with
    | Ptyp_poly([],inner) -> tactic_annotation inner
    | Ptyp_constr({txt=Longident.Lident "tactic";_},[]) -> true
    | _ -> false

  let rec all_list accept expr = match expr.pexp_desc with
    | Pexp_construct({txt=Longident.Lident "[]";_},None) -> true
    | Pexp_construct({txt=Longident.Lident "::";_},Some {pexp_desc=Pexp_tuple [head;tail];_}) ->
        accept head && all_list accept tail
    | _ -> false

  let rec named_rewrite expr = match expr.pexp_desc with
    | Pexp_ident _ -> true
    | _ -> (match call expr [] with "GSYM",[rule] -> named_rewrite rule | _ -> false)

  let applied_rewrite_conversion expr =
    let rec conversion expr = match call expr [] with
      | "thenc_",[first;second] -> conversion first && conversion second
      | ("REWRITE_CONV" | "PURE_REWRITE_CONV" | "ONCE_REWRITE_CONV" | "PURE_ONCE_REWRITE_CONV"),[rules] ->
          all_list named_rewrite rules
      | _ -> false in
    match call expr [] with
    | "thenc_",[first;second;_] -> conversion first && conversion second
    | _ -> false

  let rec tactic_composition expr =
    let tactic expr = match expr.pexp_desc with Pexp_ident _ -> true | _ -> tactic_composition expr in
    match call expr [] with
    | ("then_" | "orelse_"),[first;second] -> tactic first && tactic second
    | "thenl_",[first;branches] -> tactic first && all_list tactic branches
    | ("REWRITE_TAC" | "ASM_REWRITE_TAC" | "SIMP_TAC" | "ASM_SIMP_TAC" | "ASM_METIS_TAC"),[rules] ->
        all_list named_rewrite rules
    | ("ASM_CASES_TAC" | "EXISTS_TAC"),[goal] -> quotation goal
    | "MAP_EVERY",[each;goals] -> call each []=("EXISTS_TAC",[]) && all_list quotation goals
    | ("REPEAT" | "TRY"),[body] -> tactic body
    | "W",[{pexp_desc=(Pexp_fun _ | Pexp_function _);_}] -> true
    | _ -> (match expr.pexp_desc with
        | Pexp_let(Asttypes.Nonrecursive,bindings,body) ->
            let immediate binding = match binding.pvb_pat.ppat_desc,binding.pvb_expr.pexp_desc with
              | Ppat_var _,(Pexp_fun _ | Pexp_function _) -> true
              | Ppat_var _,_ -> quotation binding.pvb_expr
              | _ -> false in
            List.for_all immediate bindings && tactic_composition body
        | _ -> false)

  let record_closed_tactic scope after pattern value =
    let record name =
      if local_dependencies scope value=Some [] then
        Names.add name.Location.txt (Some(Dependency(Closed_expression value))) after
      else after in
    match pattern.ppat_desc,value.pexp_desc with
    | Ppat_constraint({ppat_desc=Ppat_var name;_},typ),(Pexp_fun _ | Pexp_function _)
        when tactic_annotation typ -> record name
    | Ppat_var name,_ when tactic_composition value -> record name
    | _ -> after

  (* Some local functions close over a fixed tactic and are invoked eagerly
     on HOL quotations. Reconstruct the tactic with the quoted statement for
     export, while the observed source evaluates the original application. *)
  let record_prover scope rhs = match rhs.pexp_desc with
    | Pexp_fun(Asttypes.Nolabel,None,{ppat_desc=Ppat_var parameter;_},
        {pexp_desc=Pexp_apply(fn,[Asttypes.Nolabel,
          ({pexp_desc=Pexp_tuple [{pexp_desc=Pexp_ident {txt=Longident.Lident arg;_};_};tactic];_} as pair)]);_})
        when parameter.Location.txt=arg && (match call fn [] with "prove",[] -> true | _ -> false) &&
             local_dependencies scope fn=Some [] &&
             local_dependencies (Names.add arg None scope) tactic=Some [] ->
        Some(Prover(fn,pair,tactic))
    | _ -> None

  let literal_prover_application scope rhs = match call rhs [] with
    | helper,[goal] when quotation goal ->
        (match Names.find_opt helper scope with
         | Some(Some(Prover(fn,pair,tactic))) when local_dependencies scope fn=Some [] &&
                                                 local_dependencies scope tactic=Some [] ->
             let pair={pair with pexp_desc=Pexp_tuple [goal;tactic]} in
             Some {rhs with pexp_desc=Pexp_apply(fn,[Asttypes.Nolabel,pair])}
         | _ -> None)
    | _ -> None

  (* Definitions with an existence witness evaluate the proof before
     installing the new constant or type. Record only the proof argument. *)
  let definition_witness e = match e.pexp_desc with
    | Pexp_apply(({pexp_desc=Pexp_ident {txt=Longident.Lident
            ("new_type_definition" | "new_basic_type_definition");_};_} as fn),
            [a;b;(Asttypes.Nolabel,proof)])
        when direct_proof proof -> Some(fn,[a;b],proof)
    | Pexp_apply(({pexp_desc=Pexp_ident {txt=Longident.Lident "new_specification";_};_} as fn),
            [names;(Asttypes.Nolabel,proof)])
        when direct_proof proof -> Some(fn,[names],proof)
    | _ -> None

  let rewrite_list_argument = function
    | "GEN_REWRITE_CONV" | "GEN_REWRITE_RULE" | "GEN_REWRITE_TAC" -> Some 1
    | "extend_basic_rewrites" | "extend_basic_congs"
    | "REWRITE_CONV" | "PURE_REWRITE_CONV" | "ONCE_REWRITE_CONV" | "PURE_ONCE_REWRITE_CONV"
    | "REWRITE_RULE" | "PURE_REWRITE_RULE" | "ONCE_REWRITE_RULE" | "PURE_ONCE_REWRITE_RULE"
    | "REWRITE_TAC" | "PURE_REWRITE_TAC" | "ONCE_REWRITE_TAC" | "PURE_ONCE_REWRITE_TAC"
    | "ASM_REWRITE_RULE" | "PURE_ASM_REWRITE_RULE" | "ONCE_ASM_REWRITE_RULE" | "PURE_ONCE_ASM_REWRITE_RULE"
    | "ASM_REWRITE_TAC" | "PURE_ASM_REWRITE_TAC" | "ONCE_ASM_REWRITE_TAC" | "PURE_ONCE_ASM_REWRITE_TAC"
    | "SIMP_CONV" | "PURE_SIMP_CONV" | "ONCE_SIMP_CONV"
    | "SIMP_RULE" | "PURE_SIMP_RULE" | "ONCE_SIMP_RULE"
    | "SIMP_TAC" | "PURE_SIMP_TAC" | "ONCE_SIMP_TAC" | "ASM_SIMP_TAC" -> Some 0
    | _ -> None

  let rec terminal_body expr = match expr.pexp_desc with
    | Pexp_let(Asttypes.Nonrecursive,_,body) -> terminal_body body
    | _ -> expr

  let rec initial_expression_proofs ?terminal ?deferred ?argument_proofs ?(source_form=false)
      ?(outer_scope=Names.empty) transform expr =
    let returned_proofs = Hashtbl.create 8 in
    let proof_initializer scope rhs =
      match call rhs [] with
      | ("new_definition" | "new_basic_definition" as name),[_] when not(Names.mem name scope) ->
          (* Observe the returned definition. Export can cite its exact
             registry theorem without evaluating the initializer again. *)
          Some(rhs.pexp_loc,[],rhs)
      | head,args ->
          let local_body = match head,args with
            | "MESON",[_;goal] when quotation goal -> Some rhs
            | _ when applied_rewrite_conversion rhs -> Some rhs
            | _ -> local_proof_body scope rhs in
          match local_body with
          | Some proof -> Option.map (fun deps -> proof.pexp_loc,deps,rhs) (local_dependencies scope rhs)
          | None -> Option.map (fun proof -> rhs.pexp_loc,[],if source_form then proof else rhs)
              (literal_prover_application scope rhs) in
    let consumes_proof_tactic e = direct_proof e ||
      match call e [] with
      | "o",[_;prover;_] -> call prover []=("prove",[])
      | _ -> false in
    let rec walk scope e = match e.pexp_desc with
      | Pexp_fun(label,default,parameter,body) when Option.is_some deferred ->
          let bound,has_module=pattern_bindings parameter in
          if has_module then e else
          let scope=List.fold_left (fun known name -> Names.add name None known) scope bound in
          (* A selected proof can run after initialization. Keep each formal
             parameter in scope so a proof using one cannot be detached. *)
          let inspect=Option.get deferred in
          let body=initial_expression_proofs ?terminal ~deferred:inspect ?argument_proofs ~source_form
            ~outer_scope:scope inspect body in
          {e with pexp_desc=Pexp_fun(label,default,parameter,body)}
      | Pexp_apply _ when Option.is_some(definition_witness e) ->
          let fn,args,proof=Option.get(definition_witness e) in
          (match local_dependencies scope proof with
           | Some deps ->
               let loc=proof.pexp_loc in
               {e with pexp_desc=Pexp_apply(fn,args @ [Asttypes.Nolabel,transform (local_name loc) loc deps proof])}
           | None -> e)
      | Pexp_apply (fn,[Asttypes.Nolabel,argument]) when call fn []=("CONJ_PAIR",[]) ->
          (match proof_initializer scope argument with
           | Some(loc,deps,proof) ->
               let checked=transform (local_name loc) loc deps proof in
               {e with pexp_desc=Pexp_apply(fn,[Asttypes.Nolabel,checked])}
           | None -> finish scope e)
      | Pexp_apply (fn,args) ->
          (match List.rev args with
           | (Asttypes.Nolabel,({pexp_desc=Pexp_tuple [goal;
                 ({pexp_desc=Pexp_let _;_} as tactic)];_} as pair))::preceding
                 when consumes_proof_tactic e ->
               (* The lets run when OCaml constructs the tactic argument.
                  A postprocessing rule such as CONJ_PAIR still runs in place. *)
               let pair={pair with pexp_desc=Pexp_tuple [goal;walk scope tactic]} in
               let args=List.rev_append preceding [Asttypes.Nolabel,pair] in
               {e with pexp_desc=Pexp_apply(fn,args)}
           | _ ->
               let name,previous=call fn [] in
               match rewrite_list_argument name with
               | Some index when index < List.length previous ->
                   {e with pexp_desc=Pexp_apply(walk scope fn,args)}
               | Some index ->
                   let index=index - List.length previous in
                   let args=List.mapi (fun pos (label,arg) ->
                     if pos=index && label=Asttypes.Nolabel then label,walk_rules scope arg
                     else label,arg) args in
                   {e with pexp_desc=Pexp_apply(fn,args)}
               | None ->
                   let e=match argument_proofs with
                     | None -> e
                     | Some _ ->
                         let args=List.map (fun (label,arg) -> label,walk_argument scope arg) args in
                         {e with pexp_desc=Pexp_apply(walk scope fn,args)} in
                   finish scope e)
      | Pexp_construct ({txt=Longident.Lident "::";_},_) -> walk_rules scope e
      | Pexp_tuple values when Option.is_some argument_proofs ->
          {e with pexp_desc=Pexp_tuple(List.map (walk_argument scope) values)}
      | Pexp_constraint (inner,typ) -> {e with pexp_desc=Pexp_constraint(walk scope inner,typ)}
      | Pexp_let(recursion,bindings,body) ->
          let after=ref scope and introduced_module=ref false in
          let rewrite b =
            let bound,has_module=pattern_bindings b.pvb_pat in
            if has_module then introduced_module:=true;
            List.iter (fun n -> after:=Names.add n None !after) bound;
            if recursion=Asttypes.Recursive then b else
            let rhs=b.pvb_expr in
            match b.pvb_pat.ppat_desc,proof_initializer scope rhs with
            | Ppat_var n,Some(loc,deps,proof) ->
                after:=Names.add n.Location.txt (Some(Dependency(Proof loc))) !after;
                {b with pvb_expr=transform (local_name loc) loc deps proof}
            | _ ->
                after:=record_quotations !after b.pvb_pat rhs;
                after:=record_closed_tactic scope !after b.pvb_pat rhs;
                (match b.pvb_pat.ppat_desc,record_prover scope rhs with
                 | Ppat_var n,Some rule -> after:=Names.add n.Location.txt (Some rule) !after
                 | _ -> ());
                let value=walk scope rhs in
                (* A nested initializer can return a theorem already observed
                   at its terminal prove call. The enclosing name then denotes
                   that same theorem and can cite its original source position. *)
                let result=(terminal_body rhs).pexp_loc in
                (match b.pvb_pat.ppat_desc with
                 | Ppat_var n when Hashtbl.mem returned_proofs result ->
                     after:=Names.add n.Location.txt (Some(Dependency(Proof result))) !after
                 | _ -> ());
                {b with pvb_expr=value} in
          let bs=List.map rewrite bindings in
          let body=if !introduced_module then body else walk !after body in
          {e with pexp_desc=Pexp_let(recursion,bs,body)}
      | _ -> finish scope e
    and finish scope e =
      (* A final prove can use the preceding local theorems. Record its
         own source range and lexical prerequisites so replacing it leaves
         every preceding initializer at its original position. *)
      match terminal with
      | Some emit when not(Names.is_empty scope) && direct_proof e ->
          (match local_dependencies scope e with
           | Some (_::_ as deps) ->
               let loc=e.pexp_loc in
               Hashtbl.replace returned_proofs loc ();
               emit (local_name loc) loc deps e
           | _ -> e)
      | _ -> e
    and walk_argument scope expr =
      (* OCaml constructs an argument before applying its function. Observe
         a selected proof there at the same evaluation point. *)
      match argument_proofs,proof_initializer scope expr with
      | Some emit,Some(loc,deps,proof) -> emit (local_name loc) loc deps proof
      | _ -> walk scope expr
    and walk_rules scope e = match e.pexp_desc with
      | Pexp_construct (({txt=Longident.Lident "::";_} as head),
            Some ({pexp_desc=Pexp_tuple [rule;rest];_} as pair)) ->
          let rule=match proof_initializer scope rule with
            | Some(loc,deps,proof) -> transform (local_name loc) loc deps proof
            | None -> walk scope rule in
          let pair={pair with pexp_desc=Pexp_tuple [rule;walk_rules scope rest]} in
          {e with pexp_desc=Pexp_construct(head,Some pair)}
      | _ -> e in
    walk outer_scope expr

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

  (* Tuple initializers may build several tactics in a local module. Locate
     theorem rules applied to literal HOL quotations at initialization time.
     Tuple sites are opt-in. The observer checks that every requested site
     actually runs, and the importer compares its original kernel sequent. *)
  let tuple_initializer_rules transform root =
    let base=Ast_mapper.default_mapper in
    let expr self e =
      if literal_fact e then
          let loc=e.pexp_loc in transform (local_name loc) loc [] e
      else match e.pexp_desc with
        | Pexp_let _ | Pexp_letmodule _ | Pexp_apply _ | Pexp_tuple _
        | Pexp_sequence _ | Pexp_constraint _ -> base.expr self e
        | _ -> e in
    let module_expr self m = match m.pmod_desc with
      | Pmod_structure _ | Pmod_constraint _ -> base.module_expr self m
      | _ -> m in
    let structure_item self item = match item.pstr_desc with
      | Pstr_eval _ | Pstr_value _ | Pstr_module _ -> base.structure_item self item
      | _ -> item in
    let mapper={base with expr;module_expr;structure_item} in mapper.expr mapper root

  let initial_local_proofs ?terminal ?deferred ?argument_proofs ?source_form transform outer =
    let rec pattern_shape pattern = match pattern.ppat_desc with
      | Ppat_constraint(inner,_) -> pattern_shape inner
      | shape -> shape in
    match pattern_shape outer.pvb_pat with
    | Ppat_var _ | Ppat_construct({txt=Longident.Lident "::";_},_) ->
        {outer with pvb_expr=initial_expression_proofs ?terminal ?deferred ?argument_proofs ?source_form transform outer.pvb_expr}
    | Ppat_tuple _ when Option.is_some(definition_witness outer.pvb_expr) ->
        {outer with pvb_expr=initial_expression_proofs ?source_form transform outer.pvb_expr}
    | Ppat_tuple _ ->
        let rhs=initial_expression_proofs ?terminal ?deferred ?argument_proofs ?source_form transform outer.pvb_expr in
        {outer with pvb_expr=tuple_initializer_rules transform rhs}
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

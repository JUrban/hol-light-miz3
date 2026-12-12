(* Inventory theorem values hidden by an explicitly constrained module.
   The normal OCaml toplevel executes the original structure once. *)
needs "miz3/miz3_binding_log.ml";;
unset_jrh_lexer;;
module Miz3_private_modules = struct
  open Parsetree
  open Ast_helper

  let pending = ref []
  let remember key (value : thm) = pending := (key,value)::!pending

  let term_values = ref (Hashtbl.create 32)
  let remember_term key (value : term) = Hashtbl.replace !term_values key value

  let reify_term value =
    let plain=string_of_term value in
    let typed="(" ^ plain ^ " : " ^ string_of_type (type_of value) ^ ")" in
    let agrees spelling=try parse_term spelling=value with Failure _ | Noparse -> false in
    let spelling=List.find agrees [plain;typed] in
    Exp.apply (Exp.ident(Location.mknoloc(Longident.Lident "parse_term")))
              [Asttypes.Nolabel,Exp.constant(Const.string spelling)]

  (* The public signature can hide an entire nested module. Keep compiler
     paths for simple applications in the original initializer. A standalone
     citation may use a spelling only if it resolves to the same declaration. *)
  let resolve_input ?(public=(fun _ _ -> None)) ?(rule=(fun _ _ -> raise Not_found)) declarations typed =
    (* The compiler and source reader may spell the filename differently.
       Match positions inside this one initializer by byte range and name.
       Reject a range that the compiler associates with different objects. *)
    let key id=id.Location.loc.loc_start.Lexing.pos_cnum,id.loc.loc_end.pos_cnum,id.txt in
    let record same table id v =
      let k=key id in match Hashtbl.find_opt table k with
      | None -> Hashtbl.add table k (Some v)
      | Some(Some prior) when same prior v -> ()
      | _ -> Hashtbl.replace table k None in
    let find table id=match Hashtbl.find table (key id) with
      | Some v -> v | None -> raise Not_found in
    let values=Hashtbl.create 32 and constructors=Hashtbl.create 8 and parameters=Hashtbl.create 8 in
    let expr self e =
      (match e.Typedtree.exp_desc with
       | Typedtree.Texp_function {cases;_} -> List.iter (fun c ->
           match c.Typedtree.c_lhs.pat_desc with
           | Typedtree.Tpat_var(symbol,n) -> record Ident.same parameters n symbol
           | _ -> ()) cases
       | Typedtree.Texp_let(Asttypes.Nonrecursive,bindings,_) -> List.iter (fun b ->
           match b.Typedtree.vb_pat.pat_desc with
           | Typedtree.Tpat_var(symbol,n) -> record Ident.same parameters n symbol
           | _ -> ()) bindings
       | Typedtree.Texp_ident(p,id,_) -> record Path.same values id p
       | Typedtree.Texp_construct(id,c,_) -> record Types.Uid.equal constructors id c.Types.cstr_uid
       | _ -> ());
      Tast_iterator.default_iterator.expr self e in
    let visitor={Tast_iterator.default_iterator with expr} in visitor.expr visitor typed;
    fun cite input ->
      let env= !Toploop.toplevel_env in
      let rec mapper locals : Ast_mapper.mapper =
      let adapt (self:Ast_mapper.mapper) e=match e.pexp_desc with
        | Pexp_fun(Asttypes.Nolabel,None,({ppat_desc=Ppat_var n;_} as pat),body) ->
            let symbol=find parameters n in
            let inner=mapper (Ident.add symbol n.txt locals) in
            {e with pexp_desc=Pexp_fun(Asttypes.Nolabel,None,pat,inner.expr inner body)}
        | Pexp_let(Asttypes.Nonrecursive,bindings,body) ->
            (* Every initializer in a simultaneous let sees the preceding
               environment. Only its body sees the variables bound together. *)
            let bind names b=match b.pvb_pat.ppat_desc with
              | Ppat_var n -> Ident.add (find parameters n) n.txt names
              | _ -> raise Not_found in
            let body_mapper=mapper (List.fold_left bind locals bindings) in
            let bindings=List.map (fun b -> {b with pvb_expr=self.expr self b.pvb_expr}) bindings in
            {e with pexp_desc=Pexp_let(Asttypes.Nonrecursive,bindings,body_mapper.expr body_mapper body)}
        | Pexp_ident id ->
            let want=find values id in
            let same lid=try
              let path,_=Env.lookup_value ~use:false ~loc:id.loc lid env in Path.same path want
              with Env.Error _ | Not_found -> false in
            let bound=match want,id.txt with
              | Path.Pident symbol,Longident.Lident n ->
                  (try Ident.find_same symbol locals=n with Not_found -> false)
              | _ -> false in
            if bound || same id.txt then e else
            (match Longident.unflatten (String.split_on_char '.' (Path.name want)) with
             | Some lid when same lid -> {e with pexp_desc=Pexp_ident {id with txt=lid}}
             | _ -> (match want with
                 | Path.Pident symbol ->
                     (match Ident.find_same symbol !declarations with
                      | loc,name ->
                          (match public loc name with
                           | Some lid -> {e with pexp_desc=Pexp_ident {id with txt=lid}}
                           | None -> cite loc name)
                      | exception Not_found -> rule symbol cite)
                 | _ -> raise Not_found))
        | Pexp_construct(id,_) ->
            let wanted=find constructors id in
            let got=Env.lookup_constructor ~use:false ~loc:id.loc Env.Positive id.txt env in
            if not(Types.Uid.equal wanted got.Types.cstr_uid) then raise Not_found;
            Ast_mapper.default_mapper.expr self e
        | Pexp_apply _ | Pexp_tuple _ | Pexp_constant _ -> Ast_mapper.default_mapper.expr self e
        | _ -> raise Not_found in
      {Ast_mapper.default_mapper with expr=adapt} in
      let m=mapper Ident.empty in
      let result=m.expr m input in
      ignore(Typecore.type_expression env result); result

  let capture_pattern_types ?(public=(fun _ _ -> None)) ?on_term structure =
    let env= !Toploop.toplevel_env in
    let original,_,_,_,_=Typemod.type_structure env structure in
    let expected=Option.get !Miz3_binding_log.theorem_type in
    let term_type=(Typetexp.transl_simple_type env true
      (Typ.constr (Location.mknoloc(Longident.Lident "term")) [])).Typedtree.ctyp_type in
    let proven=Hashtbl.create 32 and declarations=ref Ident.empty in
    (* Keep the source of a private, nonrecursive theorem-rule composition.
       The compiler symbol distinguishes successive definitions of the same name. *)
    let local_values=ref Ident.empty and sources=Hashtbl.create 32 in
    let collect self b =
      (match b.pvb_pat.ppat_desc,b.pvb_expr.pexp_desc with
       | Ppat_var n,Pexp_apply({pexp_desc=Pexp_ident {txt=Longident.Lident "o";_};_},
                               [(Asttypes.Nolabel,_);(Asttypes.Nolabel,_)]) ->
           Hashtbl.replace sources n.loc b.pvb_expr
       | _ -> ());
      Ast_iterator.default_iterator.value_binding self b in
    let visitor={Ast_iterator.default_iterator with value_binding=collect} in
    visitor.structure visitor structure;
    let _,model=Env.lookup_value ~use:false ~loc:Location.none (Longident.Lident "GSYM") env in
    let rule symbol cite=(Ident.find_same symbol !local_values) cite in
    let rec walk scope m = match m.Typedtree.mod_desc with
      | Typedtree.Tmod_constraint(inner,_,_,_) -> walk scope inner
      | Typedtree.Tmod_structure s -> List.iter (fun item -> match item.Typedtree.str_desc with
          | Typedtree.Tstr_value(recursion,bs) -> List.iter (fun b ->
              let resolve=lazy (resolve_input ~public ~rule declarations b.Typedtree.vb_expr) in
              let rec record (p:Typedtree.pattern) = match p.pat_desc with
                | Typedtree.Tpat_tuple ps -> List.iter record ps
                | Typedtree.Tpat_var(symbol,n) when Ctype.is_equal p.pat_env false [p.pat_type] [expected] ->
                    declarations:=Ident.add symbol (n.loc,String.concat "." (scope@[n.txt])) !declarations;
                    Hashtbl.replace proven n.loc (Lazy.force resolve)
                | Typedtree.Tpat_var(symbol,n) when Ctype.is_equal p.pat_env false [p.pat_type] [term_type] ->
                    Option.iter (fun register ->
                      let value=register n.loc (String.concat "." (scope@[n.txt])) in
                      local_values:=Ident.add symbol (fun _ -> value ()) !local_values) on_term
                | _ -> () in
              record b.Typedtree.vb_pat;
              let p=b.Typedtree.vb_pat in
              (match recursion,p.pat_desc with
               | Asttypes.Nonrecursive,Typedtree.Tpat_var(symbol,n) when
                    Ctype.is_equal p.pat_env false [p.pat_type] [model.Types.val_type] ->
                    Option.iter (fun source ->
                      local_values:=Ident.add symbol (fun cite -> (Lazy.force resolve) cite source) !local_values)
                      (Hashtbl.find_opt sources n.loc)
               | _ -> ())) bs
          | Typedtree.Tstr_module b -> Option.iter (fun n -> walk (scope@[n]) b.Typedtree.mb_expr) b.mb_name.txt
          | _ -> ()) s.Typedtree.str_items
      | _ -> () in
    List.iter (fun s -> match s.Typedtree.str_desc with
      | Typedtree.Tstr_module b -> Option.iter (fun n -> walk [n] b.Typedtree.mb_expr) b.mb_name.txt | _ -> ()) original.Typedtree.str_items;
    proven

  let execute file structure =
    let exported_values=Hashtbl.create 16 in
    (* A public theorem in a restricted module is normally observed only at
       module return. Link an earlier lexical reference directly to its public
       spelling when both paths still denote the very same kernel object. *)
    let public loc name =
      let p=loc.Location.loc_start in
      let key=file,p.pos_lnum,p.pos_cnum-p.pos_bol,name in
      match Hashtbl.find_opt exported_values key with
      | None -> None
      | Some th ->
          let lid=Option.get (Longident.unflatten (String.split_on_char '.' name)) in
          let env= !Toploop.toplevel_env in
          (try
             let path,desc=Env.lookup_value ~use:false ~loc lid env in
             if Ctype.is_equal env false [desc.Types.val_type] [Option.get !Miz3_binding_log.theorem_type] &&
                Toploop.eval_value_path env path==Obj.repr th then Some lid else None
           with Env.Error _ | Not_found -> None) in
    let values=Hashtbl.create 32 and term_sites=Hashtbl.create 32 in
    let on_term loc name =
      let pos=loc.Location.loc_start in
      let key=file,pos.pos_lnum,pos.pos_cnum-pos.pos_bol,name in
      Hashtbl.replace term_sites loc ();
      fun () -> reify_term (Hashtbl.find values key) in
    let proven=capture_pattern_types ~public ~on_term structure and inputs=Hashtbl.create 32 in
    let rec process scope items = List.concat_map (fun item -> match item.pstr_desc with
      | Pstr_module b -> (match b.pmb_name.txt with
          | Some name -> let value=body (scope@[name]) b.pmb_expr in
              [{item with pstr_desc=Pstr_module {b with pmb_expr=value}}]
          | None -> [item])
      | Pstr_value(_,bindings) ->
          let after b=List.filter_map (fun n ->
            let theorem=Hashtbl.mem proven n.Location.loc in
            if not (theorem || Hashtbl.mem term_sites n.loc) then None else
            let loc=n.loc.loc_start in
            let key=file,loc.pos_lnum,loc.pos_cnum-loc.pos_bol,String.concat "." (scope@[n.txt]) in
            if theorem then Hashtbl.replace inputs key (Hashtbl.find proven n.loc);
            let callback=if theorem then "remember" else "remember_term" in
            let fn=Exp.ident(Location.mknoloc(Longident.Ldot(Longident.Lident "Miz3_private_modules",callback))) in
            let record=Exp.apply fn [Asttypes.Nolabel,Miz3_binding_log.entry_expression key;
              Asttypes.Nolabel,Exp.ident (Location.mknoloc (Longident.Lident n.txt))] in
            Some(Str.value Asttypes.Nonrecursive [Vb.mk (Pat.any ()) record]))
            (Miz3_binding_log.pattern_names b.pvb_pat) in
          item::List.concat_map after bindings
      | _ -> [item]) items
    and body scope m = match m.pmod_desc with
      | Pmod_constraint(inner,signature) -> {m with pmod_desc=Pmod_constraint(body scope inner,signature)}
      | Pmod_structure s -> {m with pmod_desc=Pmod_structure(process scope s)}
      | _ -> m in
    let prior= !pending and prior_terms= !term_values in
    Fun.protect ~finally:(fun () -> pending:=prior; term_values:=prior_terms) (fun () ->
      pending:=[];term_values:=values;
      if not(Toploop.execute_phrase true Format.std_formatter (Ptop_def(process [] structure))) then
        failwith ("Original module did not return: " ^ file);
      List.iter (fun ((_,_,_,name as key),theorem) ->
        let lid=Option.get (Longident.unflatten (String.split_on_char '.' name)) in
        let env= !Toploop.toplevel_env in
        let exported=try
          let path,_=Env.lookup_value ~use:false ~loc:Location.none lid env in
          Toploop.eval_value_path env path==Obj.repr theorem
          with Env.Error _ | Not_found -> false in
        if exported then Hashtbl.replace exported_values key theorem
        else Miz3_binding_log.capture_value ~private_input:(Hashtbl.find inputs key) key theorem) (List.rev !pending))

  let next=ref 0
  let saved=Hashtbl.create 8
  let run index =
    let file,structure=Hashtbl.find saved index in
    Hashtbl.remove saved index; execute file structure

  let observe root files =
    let prev= !Toploop.parse_use_file in
    Toploop.parse_use_file := (fun buf -> List.map (function
      | Ptop_def ([{pstr_desc=Pstr_module {pmb_expr={pmod_desc=(Pmod_constraint(_,_) | Pmod_structure _);_};_};_}] as items)
          as phrase when not !Miz3_source_expression.reading_source ->
          let first=(List.hd items).pstr_loc.loc_start.pos_fname in
          (match List.find_opt (fun f-> Filename.concat root f=first) files with
           | None -> phrase
           | Some file ->
               let id= !next in incr next;Hashtbl.add saved id (file,items);
               let fn=Exp.ident(Location.mknoloc(Longident.Ldot(Longident.Lident "Miz3_private_modules","run"))) in
               Ptop_def [Str.value Asttypes.Nonrecursive [Vb.mk (Pat.any ())
                 (Exp.apply fn [Asttypes.Nolabel,Exp.constant(Const.int id)])]])
      | phrase -> phrase) (prev buf))
end;;
set_jrh_lexer;;

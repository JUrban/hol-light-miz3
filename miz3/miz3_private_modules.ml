(* Inventory theorem values hidden by an explicitly constrained module.
   The normal OCaml toplevel executes the original structure once. *)
needs "miz3/miz3_binding_log.ml";;
unset_jrh_lexer;;
module Miz3_private_modules = struct
  open Parsetree
  open Ast_helper

  let pending = ref []
  let remember key (value : thm) = pending := (key,value)::!pending

  (* The public signature can hide an entire nested module. Keep compiler
     paths for simple applications in the original initializer. A standalone
     citation may use a spelling only if it resolves to the same declaration. *)
  let resolve_input declarations typed =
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
       | Typedtree.Texp_ident(p,id,_) -> record Path.same values id p
       | Typedtree.Texp_construct(id,c,_) -> record Types.Uid.equal constructors id c.Types.cstr_uid
       | _ -> ());
      Tast_iterator.default_iterator.expr self e in
    let visitor={Tast_iterator.default_iterator with expr} in visitor.expr visitor typed;
    fun cite input ->
      let env= !Toploop.toplevel_env in
      let rec mapper locals : Ast_mapper.mapper =
      let adapt self e=match e.pexp_desc with
        | Pexp_fun(Asttypes.Nolabel,None,({ppat_desc=Ppat_var n;_} as pat),body) ->
            let symbol=find parameters n in
            let inner=mapper (Ident.add symbol n.txt locals) in
            {e with pexp_desc=Pexp_fun(Asttypes.Nolabel,None,pat,inner.expr inner body)}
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
                     let loc,name=Ident.find_same symbol !declarations in cite loc name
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

  let capture_pattern_types structure =
    let env= !Toploop.toplevel_env in
    let original,_,_,_,_=Typemod.type_structure env structure in
    let expected=Option.get !Miz3_binding_log.theorem_type in
    let proven=Hashtbl.create 32 and declarations=ref Ident.empty in
    let rec walk scope m = match m.Typedtree.mod_desc with
      | Typedtree.Tmod_constraint(inner,_,_,_) -> walk scope inner
      | Typedtree.Tmod_structure s -> List.iter (fun item -> match item.Typedtree.str_desc with
          | Typedtree.Tstr_value(_,bs) -> List.iter (fun b ->
              let p=b.Typedtree.vb_pat in match p.Typedtree.pat_desc with
              | Typedtree.Tpat_var(symbol,n) when Ctype.is_equal p.pat_env false [p.pat_type] [expected] ->
                  declarations:=Ident.add symbol (n.loc,String.concat "." (scope@[n.txt])) !declarations;
                  Hashtbl.replace proven n.loc (resolve_input declarations b.Typedtree.vb_expr)
              | _ -> ()) bs
          | Typedtree.Tstr_module b -> Option.iter (fun n -> walk (scope@[n]) b.Typedtree.mb_expr) b.mb_name.txt
          | _ -> ()) s.Typedtree.str_items
      | _ -> () in
    List.iter (fun s -> match s.Typedtree.str_desc with
      | Typedtree.Tstr_module b -> Option.iter (fun n -> walk [n] b.Typedtree.mb_expr) b.mb_name.txt | _ -> ()) original.Typedtree.str_items;
    proven

  let execute file structure =
    let proven=capture_pattern_types structure and inputs=Hashtbl.create 32 in
    let rec process scope items = List.concat_map (fun item -> match item.pstr_desc with
      | Pstr_module b -> (match b.pmb_name.txt with
          | Some name -> let value=body (scope@[name]) b.pmb_expr in
              [{item with pstr_desc=Pstr_module {b with pmb_expr=value}}]
          | None -> [item])
      | Pstr_value(_,bindings) -> item::List.filter_map (fun b -> match b.pvb_pat.ppat_desc with
          | Ppat_var n when Hashtbl.mem proven n.loc ->
              let loc=n.loc.loc_start in
              let key=file,loc.pos_lnum,loc.pos_cnum-loc.pos_bol,String.concat "." (scope@[n.txt]) in
              Hashtbl.replace inputs key (Hashtbl.find proven n.loc);
              let fn=Exp.ident(Location.mknoloc(Longident.Ldot(Longident.Lident "Miz3_private_modules","remember"))) in
              let record=Exp.apply fn [Asttypes.Nolabel,Miz3_binding_log.entry_expression key;
                Asttypes.Nolabel,Exp.ident (Location.mknoloc (Longident.Lident n.txt))] in
              Some(Str.value Asttypes.Nonrecursive [Vb.mk (Pat.any ()) record])
          | _ -> None) bindings
      | _ -> [item]) items
    and body scope m = match m.pmod_desc with
      | Pmod_constraint(inner,signature) -> {m with pmod_desc=Pmod_constraint(body scope inner,signature)}
      | Pmod_structure s -> {m with pmod_desc=Pmod_structure(process scope s)}
      | _ -> m in
    let prior= !pending in
    Fun.protect ~finally:(fun () -> pending:=prior) (fun () ->
      pending:=[];
      if not(Toploop.execute_phrase true Format.std_formatter (Ptop_def(process [] structure))) then
        failwith ("Original module did not return: " ^ file);
      List.iter (fun ((_,_,_,name as key),theorem) ->
        let lid=Option.get (Longident.unflatten (String.split_on_char '.' name)) in
        let exported=try ignore(Env.lookup_value ~use:false ~loc:Location.none lid !Toploop.toplevel_env);
                         true with Env.Error _ | Not_found -> false in
        if not exported then Miz3_binding_log.capture_value ~private_input:(Hashtbl.find inputs key) key theorem) (List.rev !pending))

  let next=ref 0
  let saved=Hashtbl.create 8
  let run index =
    let file,structure=Hashtbl.find saved index in
    Hashtbl.remove saved index; execute file structure

  let observe root files =
    let prev= !Toploop.parse_use_file in
    Toploop.parse_use_file := (fun buf -> List.map (function
      | Ptop_def ([{pstr_desc=Pstr_module {pmb_expr={pmod_desc=Pmod_constraint(_,_);_};_};_}] as items)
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

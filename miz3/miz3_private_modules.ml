(* Inventory theorem values hidden by an explicitly constrained module.
   The normal OCaml toplevel executes the original structure once. *)
needs "miz3/miz3_binding_log.ml";;
unset_jrh_lexer;;
module Miz3_private_modules = struct
  open Parsetree
  open Ast_helper

  let pending = ref []
  let remember key (value : thm) = pending := (key,value)::!pending

  let capture_pattern_types structure =
    let env= !Toploop.toplevel_env in
    let original,_,_,_,_=Typemod.type_structure env structure in
    let expected=Option.get !Miz3_binding_log.theorem_type in
    let proven=Hashtbl.create 32 in
    let rec walk m = match m.Typedtree.mod_desc with
      | Typedtree.Tmod_constraint(inner,_,_,_) -> walk inner
      | Typedtree.Tmod_structure s -> List.iter (fun item -> match item.Typedtree.str_desc with
          | Typedtree.Tstr_value(_,bs) -> List.iter (fun b ->
              let p=b.Typedtree.vb_pat in match p.Typedtree.pat_desc with
              | Typedtree.Tpat_var(_,n) when Ctype.is_equal p.pat_env false [p.pat_type] [expected] ->
                  Hashtbl.replace proven n.Location.loc ()
              | _ -> ()) bs
          | Typedtree.Tstr_module b -> walk b.Typedtree.mb_expr
          | _ -> ()) s.Typedtree.str_items
      | _ -> () in
    List.iter (fun s -> match s.Typedtree.str_desc with
      | Typedtree.Tstr_module b -> walk b.Typedtree.mb_expr | _ -> ()) original.Typedtree.str_items;
    proven

  let execute file structure =
    let proven=capture_pattern_types structure in
    let rec process scope items = List.concat_map (fun item -> match item.pstr_desc with
      | Pstr_module b -> (match b.pmb_name.txt with
          | Some name -> let value=body (scope@[name]) b.pmb_expr in
              [{item with pstr_desc=Pstr_module {b with pmb_expr=value}}]
          | None -> [item])
      | Pstr_value(_,bindings) -> item::List.filter_map (fun b -> match b.pvb_pat.ppat_desc with
          | Ppat_var n when Hashtbl.mem proven n.loc ->
              let loc=n.loc.loc_start in
              let key=file,loc.pos_lnum,loc.pos_cnum-loc.pos_bol,String.concat "." (scope@[n.txt]) in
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
        if not exported then Miz3_binding_log.capture_value key theorem) (List.rev !pending))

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

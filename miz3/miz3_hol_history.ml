(* Versioned references for replaying and checking shadowed HOL theorems.
   The observer supplies (source selector, theorem) in declaration order. *)
needs "miz3/miz3_of_hol_input.ml";;

module Miz3_hol_history = struct
  open Miz3_hol_input
  open Parsetree

  type entry = {id:string; file:string; line:int; column:int; name:string;
                occurrence:int; order:int; theorem:thm}
  type history = {entries:(string,entry) Hashtbl.t; by_name:(string,entry list) Hashtbl.t}
  let selector file line column name occurrence =
    Printf.sprintf "@binding:%s:%d:%d:%s:%d" file line column name occurrence

  let of_bindings chronological =
    let entries = Hashtbl.create 2048 and by_name = Hashtbl.create 1024 in
    List.iteri (fun order (id,theorem) ->
      match List.rev (String.split_on_char ':' id) with
      | occ::name::col::ln::(_::_ as rest) when List.hd (List.rev rest) = "@binding" ->
          let file = String.concat ":" (List.tl (List.rev rest)) in
          let e = {id;file;line=int_of_string ln;column=int_of_string col;name;
                   occurrence=int_of_string occ;order;theorem} in
          if Hashtbl.mem entries id then invalid_arg ("duplicate selector " ^ id);
          Hashtbl.add entries id e;
          Hashtbl.replace by_name name (e::Option.value (Hashtbl.find_opt by_name name) ~default:[])
      | _ -> invalid_arg ("invalid HOL source selector " ^ id)) chronological;
    {entries;by_name}

  let prepare h entry filename b =
    (* Initializers of a simultaneous list or tuple binding see the preceding
       versions of all its components, even when a sibling is recorded first. *)
    let cutoff = if List.length b.names = 1 then entry.order else
      Hashtbl.fold (fun (l,c,n) sibling cutoff ->
        if sibling.rhs.pexp_loc <> b.rhs.pexp_loc then cutoff else
        match Hashtbl.find_opt h.entries (selector entry.file l c n entry.occurrence) with
        | Some e -> min cutoff e.order | None -> cutoff) (bindings filename) entry.order in
    let candidates = Hashtbl.create 4 in
    let gather self expr =
      (match expr.pexp_desc with
       | Pexp_ident {Location.txt=lid;_} ->
           let name = String.concat "." (Longident.flatten lid) in
           (match Hashtbl.find_opt h.by_name name with
            | Some ((latest::_::_) as versions) ->
                (match List.find_opt (fun e -> e.order < cutoff) versions with
                 | Some earlier when earlier.id <> latest.id ->
                     Hashtbl.replace candidates lid earlier
                 | _ -> ())
            | _ -> ())
       | _ -> ());
      Ast_iterator.default_iterator.expr self expr in
    let visit = {Ast_iterator.default_iterator with expr=gather} in
    visit.expr visit b.rhs;
    if Hashtbl.length candidates = 0 then b.rhs,[] else
    let env = !Toploop.toplevel_env in
    let typed = Typecore.type_expression env b.rhs in
    let refs = Hashtbl.create 8 in
    let locate self expr =
      (match expr.Typedtree.exp_desc with
       | Typedtree.Texp_ident(path,loc,_) ->
           (match Hashtbl.find_opt candidates loc.Location.txt with
            | None -> ()
            | Some e ->
                (try let outer,_ = Env.lookup_value ~use:false ~loc:loc.Location.loc loc.Location.txt env in
                     if Path.same outer path then Hashtbl.replace refs (expr.Typedtree.exp_loc,loc.Location.txt) e
                 with Env.Error _ | Not_found -> ()))
       | _ -> ());
      Tast_iterator.default_iterator.expr self expr in
    let walk = {Tast_iterator.default_iterator with expr=locate} in
    walk.expr walk typed;
    let used = ref [] in
    let replace self expr = match expr.pexp_desc with
      | Pexp_ident loc when Hashtbl.mem refs (expr.pexp_loc,loc.Location.txt) ->
          let e = Hashtbl.find refs (expr.pexp_loc,loc.Location.txt) in
          if not (List.mem e.id !used) then used := e.id::!used;
          Miz3_import_facts.register e.id e.theorem;
          let getter = Ast_helper.Exp.ident (Location.mknoloc
             (Longident.Ldot(Longident.Lident "Miz3_import_facts","get"))) in
          call getter [str e.id]
      | _ -> Ast_mapper.default_mapper.expr self expr in
    let mapper = {Ast_mapper.default_mapper with expr=replace} in
    let rhs = mapper.expr mapper b.rhs in rhs,List.rev !used

  let import h ~root ~at id =
    let entry = Hashtbl.find h.entries id in
    let filename = Filename.concat root entry.file in
    let b = binding filename entry.line entry.column entry.name in
    let current = !Toploop.toplevel_env in
    let imported,deps = at id (fun () -> with_values current (fun () ->
      let rhs = Miz3_hol_input.qualify_rhs entry.name (input_expression b) in
      let rhs,deps = prepare h entry filename {b with rhs=rhs} in
      import_rhs ~file:filename ~occurrence:entry.occurrence ~stock:entry.theorem b rhs,deps)) in
    (match imported with
     | Sketch("UNDISCH",(_,_,Have(t,_,_))) when
         hyp entry.theorem <> [] && aconv (concl (DISCH_ALL entry.theorem)) t -> ()
     | Sketch(_,(_,_,Have(t,_,_))) when hyp entry.theorem = [] && aconv (concl entry.theorem) t -> ()
     | Native _ | Declaration _ -> ()
     | _ -> failwith ("Miz3 import changed the historical sequent " ^ id));
    imported,deps
end;;

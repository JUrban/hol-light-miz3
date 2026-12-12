(* Observe completed theorem bindings. The section observer
   captures typed values before later declarations shadow them. *)

needs "miz3/miz3_source_expression.ml";;
module Miz3_binding_log = struct
  open Parsetree
  open Ast_helper

  let captured : (string * thm) list ref = ref []
  let occurrences = Hashtbl.create 1024
  let installed = ref false
  let theorem_type = ref None
  let on_binding : (string -> unit) ref = ref ignore
  let on_theorem : (string -> thm -> unit) ref = ref (fun _ _ -> ())

  let next_selector ((file,line,column,name) as key) =
    let occurrence = Option.value (Hashtbl.find_opt occurrences key) ~default:0 in
    Hashtbl.replace occurrences key (occurrence + 1);
    Printf.sprintf "@binding:%s:%d:%d:%s:%d" file line column name occurrence

  let pending_sections = Hashtbl.create 32
  let section_hypotheses : (string,(string * term) list) Hashtbl.t = Hashtbl.create 32

  (* Save the source scope now. Publish the typed value in declaration order
     with the rest of this OCaml phrase once the module is available. *)
  let capture_section key hypotheses (theorem : thm) =
    let selector=next_selector key in
    Hashtbl.replace section_hypotheses selector hypotheses;
    Hashtbl.replace pending_sections key (selector,theorem);
    !on_theorem selector theorem

  type private_citation = Location.t -> string -> Parsetree.expression
  let private_inputs : (string,private_citation -> Parsetree.expression -> Parsetree.expression) Hashtbl.t = Hashtbl.create 32

  let capture_value ?private_input key (theorem : thm) =
    let selector=next_selector key in
    Option.iter (Hashtbl.replace private_inputs selector) private_input;
    captured := (selector,theorem) :: !captured;
    !on_theorem selector theorem;
    !on_binding selector

  let auto_local_proofs = ref false
  let bootstrap_loads = Hashtbl.create 32
  let observe_bootstrap file load =
    let strict = !Hol_loader.use_file_raise_failure and locals = !auto_local_proofs in
    Fun.protect ~finally:(fun () ->
      Hol_loader.use_file_raise_failure := strict; auto_local_proofs := locals) (fun () ->
      Hol_loader.use_file_raise_failure := true; auto_local_proofs := true;
      load ();
      Hashtbl.replace bootstrap_loads file (Digest.to_hex (Digest.file (Filename.concat !hol_dir file))))

  let local_sites : (string * int) list ref = ref []
  let local_value entry theorem = capture_value entry theorem; theorem

  (* A native quotation is already checked while executing the source. Its
     OCaml theorem object reaches this binding observer immediately afterward.
     Only a direct native quotation in the source AST may use this witness. *)
  let pending_native = ref (None : thm option)
  let native_bindings = Hashtbl.create 32
  let note_native theorem = pending_native := Some theorem; theorem
  let observe_native_files files =
    let previous = !on_theorem in
    on_theorem := (fun id theorem ->
      (match !pending_native,String.split_on_char ':' id with
       | Some checked,_::source::_ when List.mem source files && checked==theorem ->
           Hashtbl.replace native_bindings id checked
       | _ -> ());
      pending_native := None; previous id theorem)
  let observe_native_file file = observe_native_files [file]
  let was_native id theorem =
    match Hashtbl.find_opt native_bindings id with
    | Some checked -> checked==theorem | None -> false

  let capture entries =
    let env = !Toploop.toplevel_env in
    match !theorem_type with
    | None -> ()
    | Some expected ->
        List.iter (fun ((_,_,_,name) as entry) ->
          match Hashtbl.find_opt pending_sections entry with
          | Some(selector,theorem) ->
              Hashtbl.remove pending_sections entry;
              captured := (selector,theorem)::!captured;
              !on_binding selector
          | None ->
          let value =
            match Longident.unflatten (String.split_on_char '.' name) with
            | None -> None
            | Some id ->
                (try Some (Env.lookup_value ~use:false ~loc:Location.none id env)
                 with Env.Error _ | Not_found -> None) in
          match value with
          | Some (path,desc) when Ctype.is_equal env false [desc.Types.val_type] [expected] ->
              let theorem : thm = Obj.obj (Toploop.eval_value_path env path) in
              capture_value entry theorem
          | _ -> ()) entries

  (* The Jordan refinement wrapper changes both its labelling flag and the
     tactic applied after each command. A historical OCaml environment still
     points at the same mutable cells, so remember their values as well. *)
  let source_references = Hashtbl.create 32
  let track_source_reference prefix cell =
    let previous = !on_theorem in
    on_theorem := (fun id th ->
      if String.starts_with ~prefix id then begin
        let value = !cell in
        let enter () =
          let current = !cell in cell := value;
          fun () -> cell := current in
        Hashtbl.add source_references id enter
      end;
      previous id th)

  let with_source_references id convert =
    let rec run = function
      | [] -> convert ()
      | enter::rest ->
          let restore = enter () in
          Fun.protect ~finally:restore (fun () -> run rest) in
    run (Hashtbl.find_all source_references id)

  let bindings () = List.rev !captured

  let require_local_sites () =
    let actual=Hashtbl.create 32 in
    List.iter (fun (id,_) -> match String.split_on_char ':' id with
      | [_;file;_;_;name;_] when Miz3_source_expression.is_local_name name ->
          Hashtbl.replace actual (file,Miz3_source_expression.local_leaf name) ()
      | _ -> ()) !captured;
    List.iter (fun (file,offset) ->
      let name=Printf.sprintf "__miz3_local_%d" offset in
      if not (Hashtbl.mem actual (file,name)) then
        failwith (Printf.sprintf "No supported local proof observed at %s byte %d" file offset))
      !local_sites

  let when_observed roots more_bindings action =
    let pending = Hashtbl.create (List.length roots) in
    List.iter (fun selector -> Hashtbl.add pending selector ()) roots;
    List.iter (fun (selector,_) -> Hashtbl.remove pending selector) !captured;
    let check () =
      List.iter (fun (selector,_) -> Hashtbl.remove pending selector) (more_bindings ());
      if Hashtbl.length pending = 0 then begin
        on_binding := ignore;
        action ()
      end in
    on_binding := (fun selector -> Hashtbl.remove pending selector; check ());
    check ()

  let warn_shadowed (file,line,column,name) =
    Printf.eprintf "miz3: unresolved binding %s:%d:%d:%s (shadowed in its phrase)\n%!"
      file line column name

  let visible_entries on_shadowed entries =
    let seen = Hashtbl.create 16 in
    List.fold_right (fun ((_,_,_,name) as entry) visible ->
      if Hashtbl.mem seen name then begin
        on_shadowed entry;
        visible
      end else begin
        Hashtbl.add seen name ();
        entry :: visible
      end) entries []

  let pattern_names pattern =
    let names = ref [] in
    let base = Ast_iterator.default_iterator in
    let pat iterator p =
      (match p.ppat_desc with
       | Ppat_var name | Ppat_alias (_,name) -> names := name :: !names
       | _ -> ());
      base.pat iterator p in
    let iterator = { base with pat } in
    iterator.pat iterator pattern;
    List.rev !names

  let rec structure_names scope items =
    List.concat_map (fun item ->
      match item.pstr_desc with
      | Pstr_value (_,values) ->
          List.concat_map (fun binding ->
            List.map (fun name ->
              (String.concat "." (scope @ [name.Location.txt]),name.Location.loc))
              (pattern_names binding.pvb_pat)) values
      | Pstr_module binding -> module_names scope binding
      | Pstr_recmodule bindings -> List.concat_map (module_names scope) bindings
      | _ -> []) items
  and module_names scope binding =
    let rec items m = match m.pmod_desc with
      | Pmod_structure items -> items
      | Pmod_constraint (m,_) -> items m
      | _ -> [] in
    match binding.pmb_name.Location.txt with
    | None -> []
    | Some name -> structure_names (scope @ [name]) (items binding.pmb_expr)

  let lid s = Location.mknoloc (Longident.Lident s)

  let entry_expression (file,line,column,name) =
    let constant_string s = Exp.constant (Const.string s) in
    let constant_int n = Exp.constant (Const.int n) in
    Exp.tuple [constant_string file; constant_int line; constant_int column; constant_string name]

  let capture_item fn arguments =
    let fn = Exp.ident (Location.mknoloc (Longident.Ldot (Longident.Lident "Miz3_binding_log",fn))) in
    let call = Exp.apply fn (List.map (fun arg -> Asttypes.Nolabel,arg) arguments) in
    Str.value Asttypes.Nonrecursive [Vb.mk (Pat.any ()) call]

  let capture_phrase entries =
    let list = List.fold_right (fun head tail -> Exp.construct (lid "::") (Some (Exp.tuple [head;tail])))
      (List.map entry_expression entries) (Exp.construct (lid "[]") None) in
    let setting (file,_,_,name) =
      let prefix = match file,name with
        | "Jordan/tactics_refine.ml",("labels_flag" | "EVERY_STEP_TAC") -> Some "@binding:Jordan/"
        | "Rqe/rqe_tactics_ext.ml","labels_flag" -> Some "@binding:Rqe/"
        | _ -> None in
      Option.map (fun path -> capture_item "track_source_reference"
        [Exp.constant (Const.string path); Exp.ident (lid name)]) prefix in
    Ptop_def (capture_item "capture" [list] :: List.filter_map setting entries)

  (* Section modules may rebind a proved theorem when finalizing a section.
     Capture only the saturated three-argument proof constructor. *)
  let rec is_section_proof expression count =
    match expression.pexp_desc with
    | Pexp_apply (fn,args) when List.for_all (fun (label,_) -> label=Asttypes.Nolabel) args ->
        is_section_proof fn (count + List.length args)
    | Pexp_ident {Location.txt = Longident.Ldot (Longident.Lident "Sections","section_proof"); _} -> count=3
    | _ -> false

  let capture_shadowed_sections entry_of hidden items =
    let rec structure scope items = List.concat_map (fun item ->
      match item.pstr_desc with
      | Pstr_module binding ->
          (match binding.pmb_name.Location.txt with
           | Some name ->
               let expr = module_expr (scope @ [name]) binding.pmb_expr in
               [{item with pstr_desc = Pstr_module {binding with pmb_expr = expr}}]
           | None -> [item])
      | Pstr_value (_,values) ->
          item :: List.filter_map (fun binding ->
            match binding.pvb_pat.ppat_desc with
            | Ppat_var name when is_section_proof binding.pvb_expr 0 ->
                let qualified = String.concat "." (scope @ [name.Location.txt]) in
                (match entry_of (qualified,name.Location.loc) with
                 | Some ((file,_,_,_) as entry) when String.starts_with ~prefix:"Formal_ineqs/" file && Hashtbl.mem hidden entry ->
                     Hashtbl.remove hidden entry;
                     let hyps=Exp.ident (Location.mknoloc (Longident.Ldot(Longident.Lident "Sections","section_hyps"))) in
                     let unit_arg=Exp.construct (lid "()") None in
                     Some (capture_item "capture_section" [entry_expression entry;
                       Exp.apply hyps [Asttypes.Nolabel,unit_arg];Exp.ident (lid name.Location.txt)])
                 | _ -> None)
            | _ -> None) values
      | _ -> [item]) items
    and module_expr scope m = match m.pmod_desc with
      | Pmod_structure items -> {m with pmod_desc = Pmod_structure (structure scope items)}
      | Pmod_constraint (inner,signature) -> {m with pmod_desc = Pmod_constraint (module_expr scope inner,signature)}
      | _ -> m in
    structure [] items

  (* An eager lemma may initialize a conversion assembled by combinators, or
     a tuple of functions. Type the original phrase only when the syntactic
     test cannot classify an initializer. Leave the toplevel typing state
     available for the ordinary execution of that same phrase. *)
  let function_results items =
    let env = !Toploop.toplevel_env in
    let results = Hashtbl.create 8 in
    let snapshot = Btype.snapshot () in
    Fun.protect ~finally:(fun () -> Btype.backtrack snapshot) (fun () ->
      try
        let structure,_,_,_,_ = Warnings.without_warnings (fun () -> Typemod.type_structure env items) in
        let rec functions env ty = match Types.get_desc (Ctype.expand_head env ty) with
          | Types.Tarrow _ -> true
          | Types.Ttuple types -> List.for_all (functions env) types
          | _ -> false in
        let base = Tast_iterator.default_iterator in
        let value_binding self binding =
          let expr = binding.Typedtree.vb_expr in
          if functions expr.Typedtree.exp_env expr.Typedtree.exp_type then
            Hashtbl.replace results expr.Typedtree.exp_loc ();
          base.value_binding self binding in
        let iterator = {base with value_binding} in
        iterator.structure iterator structure
      with Env.Error _ | Typemod.Error _ | Typecore.Error _ | Ctype.Unify _ -> Hashtbl.clear results);
    results

  let rec initializer_result expr = match expr.pexp_desc with
    | Pexp_let(_,_,body) | Pexp_constraint(body,_) -> initializer_result body
    | _ -> expr

  let rec returns_definition_with_witness expr =
    match Miz3_source_expression.call (initializer_result expr) [] with
    | ("new_type_definition" | "new_basic_type_definition"),[_;_;_] -> true
    | "new_specification",[_;_] -> true
    | ("REWRITE_RULE" | "PURE_REWRITE_RULE" | "ONCE_REWRITE_RULE"),[_;definition] ->
        returns_definition_with_witness definition
    | _ -> false

  let returns_composed_tactic expr =
    (* HOL's Camlp5 grammar expands tactic and conversion operators here. *)
    match Miz3_source_expression.call (initializer_result expr) [] with
    | ("then_" | "then1_" | "thenl_" | "orelse_" | "thenc_" | "orelsec_"),[_;_] -> true
    | _ -> false

  let returns_syntactic_functions expr =
    let module Names = Miz3_source_expression.Names in
    let rec returns names expression = match expression.pexp_desc with
      | Pexp_constraint(inner,_) -> returns names inner
      | Pexp_ident {Location.txt=Longident.Lident name;_} -> Names.mem name names
      | Pexp_tuple items -> List.for_all (returns names) items
      | Pexp_let(recursion,bindings,body) ->
          let hidden = List.fold_left (fun current binding ->
            let bound,_ = Miz3_source_expression.pattern_bindings binding.pvb_pat in
            List.fold_right Names.remove bound current) names bindings in
          let visible = if recursion=Asttypes.Recursive then hidden else names in
          let locals = List.fold_left (fun current binding -> match binding.pvb_pat.ppat_desc with
            | Ppat_var name when returns visible binding.pvb_expr -> Names.add name.Location.txt () current
            | _ -> current) hidden bindings in
          returns locals body
      | _ -> Miz3_source_expression.returns_function expression in
    returns Names.empty expr

  let install root =
    if !installed then invalid_arg "HOL binding observer is already installed";
    if Filename.is_relative root then invalid_arg "HOL binding observer requires an absolute source directory";
    let ty = Typ.constr (Location.mknoloc (Longident.Lident "thm")) [] in
    theorem_type := Some ((Typetexp.transl_simple_type !Toploop.toplevel_env true ty).Typedtree.ctyp_type);
    let prefix = Filename.concat root "" in
    let original = !Toploop.parse_use_file in
    let entry_of (name,loc) =
        let pos = loc.Location.loc_start in
        let file = pos.Lexing.pos_fname in
        if String.starts_with ~prefix file then
          let relative = String.sub file (String.length prefix) (String.length file - String.length prefix) in
          Some (relative,pos.Lexing.pos_lnum,pos.Lexing.pos_cnum - pos.Lexing.pos_bol,name)
        else None in
    let sections = Sys.getenv_opt "MIZ3_OBSERVE_SECTION_PROOFS" <> Some "0" in
    Toploop.parse_use_file := (fun input ->
      if !Miz3_source_expression.reading_source then original input else
      List.concat_map (fun phrase -> match phrase with
        | Ptop_def original_items ->
            let items=Miz3_source_expression.rewrite
              ~in_source:(fun loc -> Option.is_some(entry_of ("",loc))) original_items in
            let items=if !local_sites=[] && not !auto_local_proofs then items else
              let inferred_functions = lazy (function_results items) in
              let selected_file = match original_items with
                | item::_ ->
                    (match entry_of("",item.pstr_loc) with
                     | Some(file,_,_,_) when List.exists (fun (f,_) -> f=file) !local_sites -> Some file
                     | _ -> None)
                | [] -> None in
              let map_locals visit =
                let rec structure scope items =
                  let at automatic name = visit automatic (String.concat "." (scope @ [name])) in
                  let terminal=if !local_sites=[] then None else Some(at (fun () -> false)) in
                  let argument_proofs=Option.map (fun _ -> at (fun () -> false)) selected_file in
                  List.map (fun item -> match item.pstr_desc with
                    | Pstr_eval(e,attrs) when scope=[] ->
                        {item with pstr_desc=Pstr_eval(Miz3_source_expression.initial_expression_proofs
                          ?terminal ?argument_proofs (at (fun () -> true)) e,attrs)}
                    | Pstr_value(recursion,bs) ->
                        let value b =
                          let expr = b.pvb_expr in
                          let automatic () = returns_syntactic_functions expr ||
                            returns_definition_with_witness expr ||
                            returns_composed_tactic expr ||
                            Hashtbl.mem (Lazy.force inferred_functions) expr.pexp_loc in
                          Miz3_source_expression.initial_local_proofs ?terminal ?deferred:terminal
                            ?argument_proofs (at automatic) b in
                        {item with pstr_desc=Pstr_value(recursion,List.map value bs)}
                    | Pstr_module m ->
                        (match m.pmb_name.txt with None -> item | Some name ->
                          {item with pstr_desc=Pstr_module {m with pmb_expr=module_expr (scope @ [name]) m.pmb_expr}})
                    | _ -> item) items
                and module_expr scope m=match m.pmod_desc with
                  | Pmod_structure body -> {m with pmod_desc=Pmod_structure(structure scope body)}
                  | Pmod_constraint(inner,sign) -> {m with pmod_desc=Pmod_constraint(module_expr scope inner,sign)}
                  | _ -> m in
                structure [] items in
              let offset loc=loc.Location.loc_start.Lexing.pos_cnum in
              let wanted=Hashtbl.create 8 in
              (match selected_file with
               | Some file ->
                     let earlier=Hashtbl.create 8 in
                     let rec require pos =
                       if not(Hashtbl.mem wanted pos) then begin
                         Hashtbl.add wanted pos ();
                         List.iter require (Option.value (Hashtbl.find_opt earlier pos) ~default:[])
                       end in
                     ignore(map_locals (fun _ _ loc deps rhs ->
                       let pos=offset loc in
                       Hashtbl.add earlier pos (List.filter_map (function
                         | _,Miz3_source_expression.Proof loc -> Some(offset loc)
                         | _,Miz3_source_expression.Closed_expression _ -> None) deps);
                       if List.mem (file,pos) !local_sites then require pos;
                       rhs))
               | None -> ());
              let wrap automatic name loc _ rhs = match entry_of(name,loc) with
                | Some key when Hashtbl.mem wanted (offset loc) || !auto_local_proofs && automatic () ->
                    let fn=Exp.ident (Location.mknoloc (Longident.Ldot(Longident.Lident "Miz3_binding_log","local_value"))) in
                    Exp.apply ~loc fn [Asttypes.Nolabel,entry_expression key;Asttypes.Nolabel,rhs]
                | _ -> rhs in
              map_locals wrap in
            let phrase=Ptop_def items in
            let entries = List.filter_map entry_of (structure_names [] items) in
            let hidden = Hashtbl.create 16 in
            let on_shadowed entry = if sections then Hashtbl.replace hidden entry () else warn_shadowed entry in
            let visible = visible_entries on_shadowed entries in
            let phrase,ordered = if Hashtbl.length hidden = 0 then phrase,visible else begin
              let instrumented = capture_shadowed_sections entry_of hidden items in
              List.iter (fun entry -> if Hashtbl.mem hidden entry then warn_shadowed entry) entries;
              Ptop_def instrumented,List.filter (fun entry -> not(Hashtbl.mem hidden entry)) entries
            end in
            (match ordered with [] -> [phrase] | found -> [phrase; capture_phrase found])
        | Ptop_dir _ -> [phrase]) (original input));
    installed := true
end;;

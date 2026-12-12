(* Record the inferred types and source ranges of selected OCaml values.
   The original parser's phrases go unchanged to the ordinary HOL loader. *)
unset_jrh_lexer;;
module Miz3_probe_generator_types = struct
  let pending = Queue.create ()
  let report () = (Queue.take pending) ()

  let install file selectors =
    let original = !Toploop.parse_use_file in
    let matches_path path = path = file || String.ends_with ~suffix:("/" ^ file) path in
    let rec inspect scope structure =
      List.iter (fun item ->
        match item.Typedtree.str_desc with
        | Typedtree.Tstr_value (_, bindings) ->
            List.iter (fun binding ->
              match binding.Typedtree.vb_pat.Typedtree.pat_desc with
              | Typedtree.Tpat_var (_, name) ->
                  let qualified = String.concat "." (scope @ [name.Location.txt]) in
                  if List.mem qualified selectors then begin
                    let range = binding.Typedtree.vb_expr.Typedtree.exp_loc in
                    let first = range.Location.loc_start.Lexing.pos_cnum in
                    let last = range.Location.loc_end.Lexing.pos_cnum in
                    let spelling = Format.asprintf "%a" Printtyp.type_scheme
                      binding.Typedtree.vb_pat.Typedtree.pat_type in
                    Printf.printf "MIZ3_GENERATOR_TYPE\t%s\t%s\t%d\t%d\t%s\n%!"
                      file qualified first last spelling
                  end
              | _ -> ()) bindings
        | Typedtree.Tstr_module binding ->
            Option.iter (fun name -> inspect_module (scope @ [name]) binding.Typedtree.mb_expr)
              binding.Typedtree.mb_name.Location.txt
        | _ -> ()) structure.Typedtree.str_items
    and inspect_module scope expr =
      match expr.Typedtree.mod_desc with
      | Typedtree.Tmod_constraint (inner, _, _, _) -> inspect_module scope inner
      | Typedtree.Tmod_structure inner -> inspect scope inner
      | _ -> () in
    let report_phrase =
      let name = Location.mknoloc (Longident.Ldot (Longident.Lident "Miz3_probe_generator_types", "report")) in
      let unit_value = Ast_helper.Exp.construct (Location.mknoloc (Longident.Lident "()")) None in
      let report = Ast_helper.Exp.apply (Ast_helper.Exp.ident name) [Asttypes.Nolabel, unit_value] in
      Parsetree.Ptop_def [Ast_helper.Str.eval report] in
    let relevant item = match item.Parsetree.pstr_desc with
      | Parsetree.Pstr_value (_, bindings) ->
          List.exists (fun binding -> match binding.Parsetree.pvb_pat.Parsetree.ppat_desc with
            | Parsetree.Ppat_var name -> List.mem name.Location.txt selectors
            | _ -> false) bindings
      | Parsetree.Pstr_module binding ->
          Option.fold ~none:false ~some:(fun name ->
            List.exists (String.starts_with ~prefix:(name ^ ".")) selectors)
            binding.Parsetree.pmb_name.Location.txt
      | _ -> false in
    Toploop.parse_use_file := (fun input ->
      List.concat_map (fun phrase -> match phrase with
        | Parsetree.Ptop_def (first :: _ as items)
          when matches_path first.Parsetree.pstr_loc.Location.loc_start.Lexing.pos_fname &&
            List.exists relevant items ->
            Queue.add (fun () ->
              let checkpoint = Btype.snapshot () in
              Fun.protect ~finally:(fun () -> Btype.backtrack checkpoint) (fun () ->
                let typed,_,_,_,_ = Typemod.type_structure !Toploop.toplevel_env items in
                inspect [] typed)) pending;
            [report_phrase; phrase]
        | _ -> [phrase]) (original input));
    fun () -> Toploop.parse_use_file := original; Queue.clear pending
end;;
set_jrh_lexer;;

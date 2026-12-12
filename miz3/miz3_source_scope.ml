(* Miz3 compiles tactic text at the toplevel. Remember which OCaml bindings
   and HOL overloads were visible when the source theorem was observed. *)
module Miz3_source_scope = struct
  let saved = Hashtbl.create 4096
  let save_rewrites = ref (fun () -> fun () -> fun () -> ())
  let save_syntax = ref (fun () -> fun () -> fun () -> ())
  let track_syntax snapshot = save_syntax := snapshot
  let track_rewrites get set =
    save_rewrites := (fun () ->
      let original = get () in fun () ->
      let current = get () in
      if original == current || original = current then (fun () -> ())
      else (set original; fun () -> set current))
  let snapshot () = !Toploop.toplevel_env,!the_interface,!the_overload_skeletons

  let install () =
    let previous = !Miz3_binding_log.on_theorem in
    Miz3_binding_log.on_theorem := (fun id th ->
      Hashtbl.replace saved id (snapshot (), !save_rewrites (), !save_syntax ()); previous id th)

  (* Native files can change their automatic prover and citation horizon
     between quotations. Save those values only for the selected source. *)
  let native_settings = Hashtbl.create 32
  let track_native_files files horizon prover =
    let previous = !Miz3_binding_log.on_theorem in
    Miz3_binding_log.on_theorem := (fun id th ->
      (match String.split_on_char ':' id with
       | _::path::_ when List.mem path files ->
           let h = !horizon and p = !prover in
           Hashtbl.replace native_settings id (fun () ->
             let old_h = !horizon and old_p = !prover in
             horizon := h; prover := p;
             fun () -> horizon := old_h; prover := old_p)
       | _ -> ());
      previous id th)

  let track_native_settings file = track_native_files [file]

  let at_with_bindings values modules id convert =
    match Hashtbl.find_opt saved id with
    | None -> convert ()
    | Some((env,interface,overloads),enter_rewrites,enter_syntax) ->
      let current,interface0,overloads0 = snapshot () in
      (* Preserve the reader's own assignment references and helpers while
         resolving the author's citations in the saved source environment. *)
      let env = List.fold_left (fun env name ->
        let path,desc = Env.lookup_value ~use:false ~loc:Location.none (Longident.Lident name) current in
        match path with Path.Pident key -> Env.add_value key desc env
        | _ -> failwith ("unexpected Miz3 reader binding " ^ name)) env values in
      let env = List.fold_left (fun env name ->
        let path,desc = Env.lookup_module ~use:false ~loc:Location.none (Longident.Lident name) current in
        match path with Path.Pident key -> Env.add_module_declaration ~check:false key Types.Mp_present desc env
        | _ -> failwith ("unexpected Miz3 reader module " ^ name)) env modules in
      let restore_rewrites = enter_rewrites () and restore_syntax = enter_syntax () in
      Toploop.toplevel_env := env;
      the_interface := interface; the_overload_skeletons := overloads;
      Fun.protect ~finally:(fun () -> Toploop.toplevel_env := current;
        the_interface := interface0; the_overload_skeletons := overloads0; restore_syntax (); restore_rewrites ())
        (fun () -> Miz3_binding_log.with_source_references id convert)

  let at id convert = at_with_bindings ["exec_tactic_out"] [] id convert

  let at_reader id convert = at_with_bindings
    ["exec_tactic_out"; "exec_thm_out"; "exec_thmlist_tactic_out"; "exec_thmtactic_out";
     "exec_conv_out"; "exec_tactic"; "exec_thm"; "exec_thmlist_tactic"; "exec_thmtactic";
     "exec_conv"; "miz3_forward_rule"; "MIZ3_HOL_CONTEXT"; "MIZ3_HOL_BRANCHES";
     "MIZ3_HOL_RULE"; "MIZ3_HOL_POST_RULE"; "MIZ3_HOL_DEFINITION"; "MIZ3_HOL_RAW";
     "MIZ3_HOL_UNREDUCED"] ["Miz3_import_facts"] id convert
  let at_native id f =
    match Hashtbl.find_opt native_settings id with
    | None -> f ()
    | Some enter ->
        let restore = enter () in
        Fun.protect ~finally:restore (fun () -> at id f)
end;;

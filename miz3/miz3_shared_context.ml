(* Fork independent developments after a common initial HOL prerequisite. *)
needs "miz3/miz3_source_expression.ml";;

module Miz3_shared_context = struct
  open Parsetree

  let first_call file =
    let path=file_on_path !load_path file in
    let ch=open_in_bin path in
    let phrases=Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      let buf=Lexing.from_channel ch in
      Location.init buf path; Miz3_source_expression.read_source buf) in
    let name=match phrases with
      | Ptop_def [{pstr_desc=Pstr_eval({pexp_desc=Pexp_apply(
          {pexp_desc=Pexp_ident {Location.txt=Longident.Lident "needs";_};_},
          [Asttypes.Nolabel,{pexp_desc=Pexp_constant(Pconst_string(name,_,_));_}]);_},_);_}]::_ -> name
      | _ -> failwith ("No initial literal needs command in " ^ file) in
    name,(path,Digest.file path,Digest.string(Marshal.to_string phrases [Marshal.No_sharing]))

  let inspect file need =
    let requested,origin=first_call file in
    if requested<>need then failwith ("Unexpected first command in " ^ file);
    origin

  let tracked_sources filename =
    let sources=Hashtbl.create 1024 and ch=open_in filename in
    Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      try while true do Hashtbl.replace sources (input_line ch) () done with End_of_file -> ());
    sources

  let prepare ?tracked files need receipt =
    let allowed=Option.map tracked_sources tracked in
    let chain file =
      let rec walk seen file =
        let request,((path,digest,_) as source)=first_call file in
        let canonical=Unix.realpath path in
        if List.mem canonical seen || List.mem (Filename.basename path,digest) !loaded_files then
          failwith ("Shared dependency crosses a loaded or cyclic entry: " ^ file);
        let tail=if request=need then [] else match allowed with
          | Some sources when Hashtbl.mem sources request -> walk (canonical::seen) request
          | _ -> failwith ("Unexpected first command in " ^ file) in
        (file,source)::tail in
      walk [] file in
    let before=List.map (fun f -> f,chain f) files in
    let cwd=Sys.getcwd () and paths= !load_path in
    let needs_binding ()=fst(Env.lookup_value ~use:false ~loc:Location.none
      (Longident.Lident "needs") !Toploop.toplevel_env) in
    let binding=needs_binding () in
    let path=file_on_path paths need in
    let dependency=Digest.file path in
    let started=Unix.gettimeofday () in
    needs need;
    let elapsed=Unix.gettimeofday () -. started in
    if not(List.mem (Filename.basename path,dependency) !loaded_files) ||
       cwd<>Sys.getcwd () || paths<> !load_path || not(Path.same binding (needs_binding ())) then
      failwith ("Shared dependency changed source loading: " ^ need);
    List.iter (fun (file,initial) ->
      if chain file<>initial then failwith ("Shared dependency changed entry parsing: " ^ file)) before;
    let ch=open_out_bin receipt in
    Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
      List.iter (fun (file,route) ->
        let _,(_,digest,tree)=List.hd route in
        Printf.fprintf ch "%s\t%s\t%s\t%s\t%s\t%.3f" file (Digest.to_hex digest)
          need (Digest.to_hex dependency) (Digest.to_hex tree) elapsed;
        if Option.is_some allowed then List.iter (fun (name,(_,source,parsed)) ->
          Printf.fprintf ch "\t%s:%s:%s" name (Digest.to_hex source) (Digest.to_hex parsed)) route;
        output_char ch '\n') before)
end;;

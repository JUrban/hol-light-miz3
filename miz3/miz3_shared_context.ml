(* Fork independent developments after their identical first needs command. *)
needs "miz3/miz3_source_expression.ml";;

module Miz3_shared_context = struct
  open Parsetree

  let inspect file need =
    let path=file_on_path !load_path file in
    let ch=open_in_bin path in
    let phrases=Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      let buf=Lexing.from_channel ch in
      Location.init buf path; Miz3_source_expression.read_source buf) in
    (match phrases with
     | Ptop_def [{pstr_desc=Pstr_eval(e,_);_}]::_ ->
         (match Miz3_source_expression.call e [] with
          | "needs",[{pexp_desc=Pexp_constant(Pconst_string(name,_,_));_}] when name=need -> ()
          | _ -> failwith ("Unexpected first command in " ^ file))
     | _ -> failwith ("No initial needs command in " ^ file));
    path,Digest.file path,Digest.string(Marshal.to_string phrases [Marshal.No_sharing])

  let prepare files need receipt =
    let before=List.map (fun f -> f,inspect f need) files in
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
    List.iter (fun (file,((path,digest,_) as original)) ->
      if inspect file need<>original || List.mem (Filename.basename path,digest) !loaded_files then
        failwith ("Shared dependency changed entry parsing or loaded the entry: " ^ file)) before;
    let ch=open_out_bin receipt in
    Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
      List.iter (fun (file,(_,digest,tree)) ->
        Printf.fprintf ch "%s\t%s\t%s\t%s\t%s\t%.3f\n" file (Digest.to_hex digest)
          need (Digest.to_hex dependency) (Digest.to_hex tree) elapsed) before)
end;;

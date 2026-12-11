(* Fork independent developments after a common initial HOL prerequisite. *)
needs "miz3/miz3_source_expression.ml";;

module Miz3_shared_context = struct
  open Parsetree

  let initial_calls count file =
    let path=file_on_path !load_path file in
      let ch=Stdlib.open_in_bin path in
      let phrases=Fun.protect ~finally:(fun () -> Stdlib.close_in ch) (fun () ->
      let buf=Lexing.from_channel ch in
      Location.init buf path; Miz3_source_expression.read_source buf) in
    let rec take n rest =
      if n=0 then [] else match rest with
      | Ptop_def [{pstr_desc=Pstr_eval({pexp_desc=Pexp_apply(
          {pexp_desc=Pexp_ident {Location.txt=Longident.Lident "needs";_};_},
          [Asttypes.Nolabel,{pexp_desc=Pexp_constant(Pconst_string(name,_,_));_}]);_},_);_}]::tail ->
          name::take (n-1) tail
      | _ -> failwith ("Expected consecutive initial literal needs commands in " ^ file) in
    take count phrases,(path,Digest.file path,Digest.string(Marshal.to_string phrases [Marshal.No_sharing]))

  let first_call file =
    let names,origin=initial_calls 1 file in List.hd names,origin

  let inspect file need =
    let requested,origin=first_call file in
    if requested<>need then failwith ("Unexpected first command in " ^ file);
    origin

  let tracked_sources filename =
    let sources=Hashtbl.create 1024 and ch=Stdlib.open_in filename in
    Fun.protect ~finally:(fun () -> Stdlib.close_in ch) (fun () ->
      try while true do Hashtbl.replace sources (Stdlib.input_line ch) () done with End_of_file -> ());
    sources

  let prepare ?tracked ?(then_needs=[]) ?(uncaptured=[]) files need receipt =
    if then_needs<>[] && Option.is_some tracked then
      invalid_arg "Additional initial needs require direct entries";
    let prefix=need::then_needs in
    let allowed=Option.map tracked_sources tracked in
    let chain file =
      let rec walk seen file =
        let requests,((path,digest,_) as source)=initial_calls (List.length prefix) file in
        let request=List.hd requests in
        if then_needs<>[] && requests<>prefix then
          failwith ("Different initial needs sequence in " ^ file);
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
    let load name =
      let path=file_on_path paths name in
      let digest=Digest.file path and started=Unix.gettimeofday () in
      needs name;
      let elapsed=Unix.gettimeofday () -. started in
      if not(List.mem (Filename.basename path,digest) !loaded_files) ||
         cwd<>Sys.getcwd () || paths<> !load_path || not(Path.same binding (needs_binding ())) then
        failwith ("Shared dependency changed source loading: " ^ name);
      name,digest,elapsed in
    let witnesses=List.map load prefix in
    List.iter (fun file ->
      let path=file_on_path paths file in
      if List.mem (Filename.basename path,Digest.file path) !loaded_files then
        failwith ("Requested inventory was loaded before the observer: " ^ file)) uncaptured;
    let _,dependency,_=List.hd witnesses in
    let elapsed=List.fold_left (fun total (_,_,seconds) -> total+.seconds) 0. witnesses in
    List.iter (fun (file,initial) ->
      if chain file<>initial then failwith ("Shared dependency changed entry parsing: " ^ file)) before;
    let ch=Stdlib.open_out_bin receipt in
    Fun.protect ~finally:(fun () -> Stdlib.close_out ch) (fun () ->
      List.iter (fun (file,route) ->
        let _,(_,digest,tree)=List.hd route in
        Printf.fprintf ch "%s\t%s\t%s\t%s\t%s\t%.3f" file (Digest.to_hex digest)
          need (Digest.to_hex dependency) (Digest.to_hex tree) elapsed;
        if Option.is_some allowed then List.iter (fun (name,(_,source,parsed)) ->
          Printf.fprintf ch "\t%s:%s:%s" name (Digest.to_hex source) (Digest.to_hex parsed)) route;
        if then_needs<>[] then List.iter (fun (name,digest,seconds) ->
          Printf.fprintf ch "\t%s:%s:%.3f" name (Digest.to_hex digest) seconds) witnesses;
        Stdlib.output_char ch '\n') before)
end;;

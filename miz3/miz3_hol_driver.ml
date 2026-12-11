(* Run by run_hol_miz3.py after loading the requested development and
   capturing its original theorem values, before loading the Miz3 checker. *)
let miz3_captured_source = Miz3_binding_log.bindings ();;
(* The source or the independent-reader module may already have loaded Miz3.
   Keep its prover, fact registry and timeout shared with the batch workers. *)
needs "miz3/miz3.ml";;
needs "miz3/miz3_hol_batch.ml";;

let run_miz3_development ?(ids=[]) ?(captured=miz3_captured_source) ?(priority_files=[]) dir files jobs seconds =
  (* Some developments require compiling this driver before their original
     sources run. The ordinary reader checks files after those sources have
     installed their own notation and overloads. *)
  Miz3_hol_input.reader_syntax := Miz3_parse_scope.snapshot ();
  let history = Miz3_hol_history.of_bindings captured in
  let requested = Hashtbl.create (List.length ids) in
  List.iter (fun id ->
    if not (Hashtbl.mem history.Miz3_hol_history.entries id) then
      failwith ("Missing historical binding " ^ id);
    Hashtbl.replace requested id ()) ids;
  let entries = List.filter_map (fun (id,_) ->
    let e = Hashtbl.find history.Miz3_hol_history.entries id in
    if (files=[] || List.mem e.Miz3_hol_history.file files) && (ids=[] || Hashtbl.mem requested id)
    then Some e else None)
    captured in
  if entries=[] then failwith "No original HOL theorem bindings matched the requested files";
  let sources = List.sort_uniq compare (List.map (fun (e:Miz3_hol_history.entry) -> e.file) entries) in
  List.iter (fun f -> ignore(Miz3_hol_input.bindings (Filename.concat !hol_dir f))) sources;
  Printf.printf "MIZ3_BATCH_BEGIN %d source bindings\n%!" (List.length entries);
  let seen = Hashtbl.create 256 in
  let rec generate candidates =
    let pending = List.filter (fun (e:Miz3_hol_history.entry) ->
      if Hashtbl.mem seen e.id then false else (Hashtbl.add seen e.id e; true)) candidates in
    if pending <> [] then begin
      Miz3_hol_batch.run ~jobs ~seconds ~history ~root:!hol_dir ~at:Miz3_source_scope.at ~dir pending;
      let dependencies = List.concat_map (fun (e:Miz3_hol_history.entry) ->
        let row = Miz3_hol_recheck.read (Filename.concat dir (Miz3_hol_batch.key e.id ^ ".tsv")) in
        let field = String.trim (List.nth (String.split_on_char '\t' row) 3) in
        List.filter_map (fun id -> if id="" then None else
          Some(Hashtbl.find history.Miz3_hol_history.entries id)) (String.split_on_char '|' field)) pending in
      generate dependencies
    end in
  (* A large imported library can precede a short article in binding order.
     Finish the article and its cited historical facts first. Index results in
     their original source order regardless of execution order. *)
  let first,later = List.partition (fun (e:Miz3_hol_history.entry) ->
    List.mem e.file priority_files) entries in
  generate first;
  generate later;
  Miz3_hol_batch.index dir (Hashtbl.fold (fun _ e acc -> e::acc) seen []);
  print_endline "MIZ3_BATCH_COMPLETE";;

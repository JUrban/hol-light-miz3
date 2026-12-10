(* Read a native proof archive using only Miz3 and the loaded HOL theory. *)
needs "miz3/miz3.ml";;
needs "miz3/miz3_hol_jobs.ml";;

module Miz3_hol_recheck = struct
  let read path =
    let ic = open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic))

  (* An exact comparison independent of both term printers. Ignore names of
     bound variables; preserve names and types of free variables and constants. *)
  let sequent th =
    let term tm =
      let buf = Buffer.create 256 in
      let tag = Buffer.add_char buf in
      let atom s = Buffer.add_string buf (string_of_int (String.length s));
                   tag ':'; Buffer.add_string buf s in
      let rec ty t = if is_vartype t then (tag 'v'; atom (dest_vartype t))
        else let name,args = dest_type t in tag 't'; atom name;
             tag '['; List.iter ty args; tag ']' in
      let rec walk scope t =
        if is_var t then (match List.assoc_opt t scope with
          | Some level -> tag 'b'; atom (string_of_int level)
          | None -> let name,typ = dest_var t in tag 'f'; atom name; ty typ)
        else if is_const t then (let name,typ = dest_const t in tag 'c'; atom name; ty typ)
        else if is_abs t then (let v,b = dest_abs t in tag 'l'; ty (type_of v);
                               walk ((v,List.length scope)::scope) b)
        else let f,x = dest_comb t in tag 'a'; walk scope f; walk scope x in
      walk [] tm; Buffer.contents buf in
    String.concat "\n" (term (concl th)::List.sort compare (List.map term (hyp th)))

  let closed_statement th = concl (DISCH_ALL th)

  let restore_hypotheses count th =
    if count < 1 || hyp th <> [] then failwith "expected a closed implication";
    funpow count UNDISCH th

  let undisch = restore_hypotheses 1

  let check ?(native=false) dir id =
    let base = Filename.concat dir (Digest.to_hex (Digest.string id)) in
    by_item_cache := undefined; just_cache := undefined;
    let parse = if native || Sys.file_exists (base ^ ".native") then miz3_native_thm_of_string else thm_of_string in
    let th = parse (read (base ^ ".miz")) in
    let th = if Sys.file_exists (base ^ ".rule") then
      match String.split_on_char ' ' (String.trim (read (base ^ ".rule"))) with
      | ["UNDISCH"] -> undisch th
      | ["UNDISCH";n] -> restore_hypotheses (int_of_string n) th
      | _ -> failwith "invalid open-sequent replay rule"
      else th in
    if sequent th <> read (base ^ ".sequent") then failwith ("different original sequent " ^ id);
    Miz3_import_facts.register id th

  let replay ?(seconds=30) ?(jobs=1) ?(manifest_name="checked.tsv") ?(prerequisites=[]) dir report_path =
    let manifest = read (Filename.concat dir manifest_name) in
    (* In a mixed source, these proofs have just been read at their original
       positions in this ordinary HOL session. Carry their checked theorems
       into the isolated replay of the remaining manifest. *)
    let earlier = List.map (fun id ->
      let th = Miz3_import_facts.get id in
      let file = Filename.concat dir (Miz3_hol_jobs.key id ^ ".sequent") in
      if sequent th <> read file then failwith ("different prerequisite sequent " ^ id);
      id,th) prerequisites in
    let ids = ref [] and required = Hashtbl.create 32 and native = Hashtbl.create 32 in
    String.split_on_char '\n' manifest |> List.iter (fun row -> if row<>"" then
      match String.split_on_char '\t' row with
      | [id;"checked";flags;deps] ->
          if List.mem "upstream-miz3" (String.split_on_char ',' flags) then Hashtbl.add native id ();
          ids := id::!ids;
          List.iter (fun dep -> if dep<>"" then Hashtbl.replace required dep ())
            (String.split_on_char '|' deps)
      | _ -> invalid_arg ("bad manifest row " ^ row));
    let ids = List.rev !ids in
    let prerequisite,independent = List.partition (Hashtbl.mem required) ids in
    let parts = report_path ^ ".parts" in
    Miz3_hol_jobs.mkdir parts;
    let path id = Filename.concat parts (Miz3_hol_jobs.key id) in
    let record id status = Miz3_hol_jobs.write (path id) (id ^ "\t" ^ status ^ "\n") in
    let work id =
      let status = try check ~native:(Hashtbl.mem native id) dir id; "checked" with
        | Mizar_error(_,(a,b,c)) -> Printf.sprintf "errors=%d,%d,%d" a b c
        | ex -> Miz3_hol_jobs.cell (Printexc.to_string ex) in
      record id status in
    let old = !timeout in
    Miz3_import_facts.isolate (fun () -> Fun.protect ~finally:(fun () -> timeout := old) (fun () ->
      timeout := seconds;
      List.iter (fun (id,th) -> Miz3_import_facts.register id th) earlier;
      List.iter work prerequisite;
      Miz3_hol_jobs.run ~jobs ~seconds:(float_of_int seconds) ~work
        ~failed:(fun id status msg -> record id (status ^ " " ^ msg)) independent));
    let out = Buffer.create 65536 in
    List.iter (fun id -> Buffer.add_string out (read (path id))) ids;
    Miz3_hol_jobs.write report_path (Buffer.contents out)
end;;

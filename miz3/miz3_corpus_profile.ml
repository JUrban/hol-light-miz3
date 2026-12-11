(* Run after the original development has loaded in an observed child. *)
needs "miz3/miz3_hol_driver.ml";;

let miz3_profile ?(captured=miz3_captured_source) ?(selected=[]) ?inventory ?(priority_files=[]) dir files previous jobs seconds =
  let read path = Miz3_hol_recheck.read path in
  let known = Hashtbl.create 65536 in
  String.split_on_char '\n' (read previous) |> List.iter (fun row -> Hashtbl.replace known row ());
  let records = match inventory,selected with
    | Some rows,[] -> rows
    | _ ->
        let rows = Miz3_source_inventory.collect ~selected captured files in
        Miz3_source_inventory.write dir rows; rows in
  let ids = List.filter_map (fun (id,digest) ->
    if Hashtbl.mem known (id ^ "\t" ^ digest) then None else Some id) records in
  let dst = Filename.concat dir "proofs" in
  if ids<>[] then run_miz3_development ~ids ~captured ~priority_files dst [] jobs seconds
  else (Miz3_hol_jobs.mkdir dst; Miz3_hol_batch.index dst []);;

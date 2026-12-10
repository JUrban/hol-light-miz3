(* Run after the original development has loaded in an observed child. *)
needs "miz3/miz3_hol_driver.ml";;

let miz3_profile ?(captured=miz3_captured_source) ?(selected=[]) dir files previous jobs seconds =
  let read path = Miz3_hol_recheck.read path in
  let known = Hashtbl.create 65536 in
  String.split_on_char '\n' (read previous) |> List.iter (fun row -> Hashtbl.replace known row ());
  let inventory = Buffer.create 65536 in
  let observed = Hashtbl.create 32 in
  let ids = List.filter_map (fun (id,th) ->
    let file = (List.nth (String.split_on_char ':' id) 1) in
    if not (List.mem file files) || (selected<>[] && not (List.mem id selected)) then None else
    let () = if selected<>[] then Hashtbl.replace observed id () in
    let row = id ^ "\t" ^ Digest.to_hex (Digest.string (Miz3_hol_recheck.sequent th)) in
    Buffer.add_string inventory (row ^ "\n");
    if Hashtbl.mem known row then None else Some id) captured in
  List.iter (fun id -> if not (Hashtbl.mem observed id) then
    failwith ("Missing selected binding in original load: " ^ id)) selected;
  Miz3_hol_jobs.write (Filename.concat dir "inventory.tsv") (Buffer.contents inventory);
  let dst = Filename.concat dir "proofs" in
  if ids<>[] then run_miz3_development ~ids ~captured dst [] jobs seconds
  else (Miz3_hol_jobs.mkdir dst; Miz3_hol_batch.index dst []);;

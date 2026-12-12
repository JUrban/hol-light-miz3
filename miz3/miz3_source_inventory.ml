(* Capture the source theorem values without requiring the Miz3 checker. *)
module Miz3_source_inventory = struct
  (* An exact comparison independent of both term printers. Ignore names of
     bound variables; preserve names and types of free variables and constants. *)
  let sequent_of_terms conclusion hypotheses =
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
    String.concat "\n" (term conclusion::List.sort compare (List.map term hypotheses))

  let sequent th = sequent_of_terms (concl th) (hyp th)

  let collect ?(selected=[]) captured files =
    let observed = Hashtbl.create 32 in
    let inventory = List.filter_map (fun (id,th) ->
      let file = List.nth (String.split_on_char ':' id) 1 in
      if not (List.mem file files) || (selected<>[] && not (List.mem id selected)) then None else begin
        if selected<>[] then Hashtbl.replace observed id ();
        Some (id,Digest.to_hex (Digest.string (sequent th)))
      end) captured in
    List.iter (fun id -> if not (Hashtbl.mem observed id) then
      failwith ("Missing selected binding in original load: " ^ id)) selected;
    inventory

  let write dir inventory =
    let file = Filename.concat dir "inventory.tsv" in
    let tmp = file ^ ".tmp" in
    let oc = open_out_bin tmp in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      List.iter (fun (id,digest) -> Printf.fprintf oc "%s\t%s\n" id digest) inventory);
    Sys.rename tmp file
end;;

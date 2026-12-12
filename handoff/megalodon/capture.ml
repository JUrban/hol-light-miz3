(* Export the native reader's typed goals and lexical steps after exact replay. *)
needs "miz3/miz3_hol_recheck.ml";;

unset_jrh_lexer;;
module Miz3_sketch_capture = struct
  (* This is the pure term encoding from hol2mg hol_export/export.ml, using
     kernel destructors for use inside the standard HOL Light toplevel. *)
  let string s =
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | c when Char.code c < 32 -> Printf.bprintf b "\\u%04x" (Char.code c)
      | c -> Buffer.add_char b c) s;
    Buffer.add_char b '"'; Buffer.contents b

  let array xs = "[" ^ String.concat "," xs ^ "]"
  let object_ xs =
    "{" ^ String.concat "," (List.map (fun (k,v) -> string k ^ ":" ^ v) xs) ^ "}"

  let rec ty t =
    if is_vartype t then array [string "v"; string (dest_vartype t)]
    else let name,args = dest_type t in array [string "c"; string name; array (List.map ty args)]

  let rec term scope t =
    if is_var t then
      match List.assoc_opt t scope with
      | Some level -> array [string "B"; string_of_int (List.length scope - 1 - level)]
      | None -> let name,typ = dest_var t in array [string "V"; string name; ty typ]
    else if is_const t then
      let name,typ = dest_const t in array [string "K"; string name; ty typ]
    else if is_abs t then
      let v,b = dest_abs t in
      let name,typ = dest_var v in
      array [string "L"; string name; ty typ; term ((v,List.length scope)::scope) b]
    else let f,x = dest_comb t in array [string "A"; term scope f; term scope x]

  let tm = term []
  let texts values = array (List.map string values)
  let terms values = array (List.map tm values)

  let by_item = function
    | Label name -> object_ ["kind",string "label"; "name",string name]
    | Thm (name,th) -> object_ ["kind",string "theorem"; "name",string name;
        "sequent_md5",string (Digest.to_hex (Digest.string (Miz3_hol_recheck.sequent th)))]
    | Tactic (name,_) -> object_ ["kind",string "tactic"; "name",string name]
    | Grow (name,_) -> object_ ["kind",string "grow"; "name",string name]
    | Hole -> object_ ["kind",string "hole"]

  let source (asl,w) = function
    | Trace_just just ->
        (match just with
        | By (by,from,previous) -> "by",["by",array (List.map by_item by);
            "from",array (List.map by_item from); "previous",string_of_bool previous]
        | Proof _ -> "proof",[]
        | Proof_expected _ -> "proof_expected",[]
        | No_steps -> "no_steps",[])
    | Trace_step (_,src,step) ->
        let text = string_of_toks (List.concat src) in
        let fix t = vsubst [w,thesis_var] t in
        let with_tm t ls = ["term",tm t; "labels",texts ls] in
        let claim t ls =
          let resolved = lhand (concl (fix_dots' asl (fix t))) in
          ("written",tm t)::with_tm resolved ls in
        let kind,data = match step with
          | Have (t,ls,_) -> "have",claim t ls
          | Now (ls,just) -> "now",with_tm (term_of_now just) ls
          | Let vs -> "let",["variables",terms vs]
          | Parameter vs -> "parameter",["variables",terms vs]
          | Assume (t,ls) -> "assume",with_tm (fix t) ls
          | Suppose (t,ls) -> "suppose",with_tm (fix t) ls
          | Thus (t,ls,_) -> "thus",claim t ls
          | Qed _ -> "qed",[]
          | Take t -> "take",["term",tm t]
          | Consider (vs,t,ls,_) -> "consider",("variables",terms vs)::with_tm (fix t) ls
          | Set (t,ls) -> "set",with_tm t ls
          | Cases _ -> "cases",[]
          | Exec (name,_) -> "exec",["name",string name]
          | Bracket_proof | Bracket_end | Bracket_case -> "bracket",[]
          | Empty_step -> "empty",[]
          | Error _ | Error_point -> "error",[] in
        kind,("text",string text)::data

  let encode id th roots =
    let facts = Hashtbl.create 32 and fact_entries = ref [] in
    let fact t = match Hashtbl.find_opt facts t with
      | Some i -> i
      | None ->
          let i = Hashtbl.length facts in
          Hashtbl.add facts t i;
          fact_entries := tm t :: !fact_entries;
          i in
    let goal (asl,w) = object_ ["goal",tm w; "assumptions",array
      (List.map (fun (label,th) -> array [string label; string_of_int (fact (concl th))]) asl)] in
    let rec event path trace =
      let kind,values = source trace.trace_before trace.trace_source in
      let children = List.mapi (fun i child -> event (path ^ "." ^ string_of_int (i + 1)) child) trace.trace_children in
      object_ (["path",string path; "kind",string kind; "before",goal trace.trace_before;
        "after",array (List.map goal trace.trace_after); "children",array children] @ values) in
    let steps = List.mapi (fun i trace -> event (string_of_int (i + 1)) trace) roots in
    object_ ["selector",string id; "concl",tm (concl th); "hyps",terms (hyp th);
      "facts",array (List.rev !fact_entries); "trace",array steps]

  let register_references input bindings =
    let path = Filename.concat input "references.txt" in
    if Sys.file_exists path then begin
      let ids = Hashtbl.create 32 in
      List.iter (fun id -> Hashtbl.replace ids id ())
        (String.split_on_char '\n' (Miz3_hol_recheck.read path));
      List.iter (fun (id, th) -> if Hashtbl.mem ids id then
        let expected = Filename.concat input (Miz3_hol_jobs.key id ^ ".sequent") in
        if Sys.file_exists expected && Miz3_hol_recheck.sequent th = Miz3_hol_recheck.read expected then
          Miz3_import_facts.register id th) bindings
    end

  let capture ?(at=(fun _ f -> f ())) ?(prepare=ignore) ?selectors ~input ~output ~jobs ~seconds () =
    let list_file = Option.value selectors ~default:(Filename.concat input "selectors.txt") in
    let rows = String.split_on_char '\n' (Miz3_hol_recheck.read list_file) in
    let stem id = Filename.concat output (Miz3_hol_jobs.key id) in
    let record id status message =
      Miz3_hol_jobs.write (stem id ^ ".tsv")
        (String.concat "\t" [id;status;Miz3_hol_jobs.cell message] ^ "\n") in
    let work id =
      try
        prepare id;
        let (),roots = miz3_trace_proof (fun () -> at id (fun () -> Miz3_hol_recheck.check input id)) in
        let th = Miz3_import_facts.get id in
        Miz3_hol_jobs.write (stem id ^ ".json") (encode id th roots ^ "\n");
        record id "checked" ""
      with
      | Mizar_error (steps, (a,b,c)) ->
          let first = List.find_opt (fun (error,_) -> error > 0) (src_of_steps steps) in
          let detail = match first with
            | Some (error,(_,src,_)) -> Printf.sprintf "; step error %d at %s" error src
            | None -> "" in
          record id "source_context_failure" (Printf.sprintf "Miz3 errors %d,%d,%d%s" a b c detail)
      | ex -> record id "source_context_failure" (Printexc.to_string ex) in
    Miz3_hol_jobs.run ~jobs ~seconds:(float_of_int seconds) ~work ~failed:record
      (List.filter (fun id -> id <> "" &&
        not (Sys.file_exists (stem id ^ ".json") && Sys.file_exists (stem id ^ ".tsv"))) rows)
end;;
set_jrh_lexer;;

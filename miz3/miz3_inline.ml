(* Check embedded proof text when its original OCaml binding is evaluated. *)
needs "miz3/make.ml";;
needs "miz3/miz3_hol_recheck.ml";;
module Miz3_inline = struct
  let on_checked = ref (fun (_:string) (_:thm) -> ())
  let with_parser f =
    let old = !timeout in
    Fun.protect ~finally:(fun () -> timeout := old) (fun () ->
      timeout := max 180 old; f ())
  let prerequisite dir id = with_parser (fun () -> Miz3_hol_recheck.check dir id)
  let before_proof = ref (fun (_:string) -> ())
  let use_prerequisites dir =
    let entries=Hashtbl.create 16 and checked=Hashtbl.create 16 in
    let manifest=Miz3_hol_recheck.read (Filename.concat dir "by-binding.tsv") in
    List.iter (fun row -> if row<>"" then
      match String.split_on_char '\t' row with
      | id::(_::_ as deps) when not(Hashtbl.mem entries id) -> Hashtbl.add entries id deps
      | _ -> failwith "Invalid Miz3 prerequisite manifest") (String.split_on_char '\n' manifest);
    before_proof := (fun id -> match Hashtbl.find_opt entries id with
      | None -> ()
      | Some deps -> List.iter (fun dep -> if not(Hashtbl.mem checked dep) then
          (prerequisite dir dep; Hashtbl.add checked dep ())) deps)
  let check ?(native=false) id text = with_parser (fun () ->
      !before_proof id;
      by_item_cache := undefined; just_cache := undefined;
      try (if native then miz3_native_thm_of_string else thm_of_string) text with ex ->
        Printf.eprintf "Embedded Miz3 proof failed at %s\n%!" id; raise ex)
  let save id th = !on_checked id th; Miz3_import_facts.register id th; th
  let theorem id text = save id (check id text)
  let native_theorem id text = save id (check ~native:true id text)
  let open_theorem count id text =
    let closed=check id text in
    save id (Miz3_hol_recheck.restore_hypotheses count closed)
  let undisch_theorem = open_theorem 1
  let restore goal id th =
    let claim = concl th in
    let mismatch () = failwith ("different source statement at " ^ id) in
    if hyp th <> [] then mismatch ();
    let tys = try miz3_invented_inst claim goal with Failure _ -> mismatch () in
    (* Stock HOL's prove returns the source quotation, including its binder
       spellings. Later conversions sometimes examine exactly those names. *)
    let original_goal = inst (map (fun (a,b) -> b,a) tys) goal in
    let restored = if claim = original_goal then th else EQ_MP (ALPHA claim original_goal) th in
    let result = if tys=[] then restored else INST_TYPE tys restored in
    if concl result <> goal then mismatch ();
    ignore(save id restored); result
  let prove (goal,(id,text)) = restore goal id (check id text)
  (* The ordinary HOL quotation supplies the thesis and all its free
     parameters. Parse only the written proof block in that environment. *)
  let prove_block (goal,(id,text)) = with_parser (fun () ->
    !before_proof id;
    by_item_cache:=undefined; just_cache:=undefined;
    try
      let toks=lex2 text in
      let status,src,just=match toks with
        | (_,Resword "by",_)::_ ->
            (* Use the native parser for the entire citation, including its
               nested HOL tactic arguments. Only a single closed step fits. *)
            (match parse_proof ("T " ^ text) with
             | [status,src,Have(_,[],(By(items,[],false) as just))]
               when not(List.exists (function Hole | Grow _ -> true | _ -> false) items) ->
                 status,src,just
             | _ -> failwith "expected a complete Miz3 by-clause")
        | _ ->
            let just,rest=just_of_toks (frees goal) (fix_semi toks) in
            (match just,rest with Proof(Some _,_,_),[] -> ()
             | _ -> failwith "expected a complete Miz3 proof block");
            let status,src,_=parse_step [] (lex2 "T;") in status,src,just in
      (* The source fields supply positions for diagnostics. Have carries
         the original HOL term, which the proof must establish exactly. *)
      let _,errors,th=miz3_check_proof false [status,src,Have(goal,[],just)] in
      if errors<>(0,0,0) then failwith "invalid Miz3 proof block";
      restore goal id th
    with ex -> Printf.eprintf "Embedded Miz3 proof failed at %s\n%!" id; raise ex)
  (* Keep the surrounding HOL88 or TAC_PROOF call and its original arguments. *)
  let tactic (id,text) ((_,goal) as state) =
    ACCEPT_TAC (prove (goal,(id,text))) state
end;;

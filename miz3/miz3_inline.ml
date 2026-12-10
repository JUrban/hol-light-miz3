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
  let check ?(native=false) id text = with_parser (fun () ->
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
  let prove (goal,(id,text)) =
    let th = check id text in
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
  (* Keep the surrounding HOL88 or TAC_PROOF call and its original arguments. *)
  let tactic (id,text) ((_,goal) as state) =
    ACCEPT_TAC (prove (goal,(id,text))) state
end;;

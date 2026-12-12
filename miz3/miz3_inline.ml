(* Check embedded proof text when its original OCaml binding is evaluated. *)
needs "miz3/make.ml";;
needs "miz3/miz3_hol_recheck.ml";;
unset_jrh_lexer;;
module Miz3_inline_scope = struct
  (* OCaml evaluates the body of a module before its qualified name denotes a
     runtime value. Resolve a cited theorem against the typed lexical value
     supplied at the original binding. Keep the standalone Miz3 text intact. *)
  type values = {facts:(string * thm) list; conversions:(string * (term -> thm)) list;
                 rules:(string * (thm -> thm)) list; indexed_rules:(string * (int -> thm -> thm)) list;
                 terms:(string * term) list; term_arrays:(string * term array) list; fact_arrays:(string * thm array) list}
  let current = ref {facts=[]; conversions=[]; rules=[]; indexed_rules=[]; terms=[]; term_arrays=[]; fact_arrays=[]}
  let local_fact name = List.assoc name !current.facts
  let local_conversion name = List.assoc name !current.conversions
  let local_indexed_rule name = List.assoc name !current.indexed_rules
  let local_rule name = List.assoc name !current.rules
  let local_term name = List.assoc name !current.terms
  let local_term_array name = List.assoc name !current.term_arrays
  let local_fact_array name = List.assoc name !current.fact_arrays
  let with_facts ?(term_arrays=[]) ?(fact_arrays=[]) ?(terms=[]) ?(conversions=[]) ?(rules=[]) ?(indexed_rules=[]) facts f =
    if facts=[] && terms=[] && conversions=[] && rules=[] && indexed_rules=[] && term_arrays=[] && fact_arrays=[] then f () else
    let prior= !current and scope= !miz3_citation_scope in
    let getter name =
      if List.mem_assoc name facts then Some "local_fact"
      else if List.mem_assoc name term_arrays then Some "local_term_array"
      else if List.mem_assoc name fact_arrays then Some "local_fact_array"
      else if List.mem_assoc name terms then Some "local_term"
      else if List.mem_assoc name indexed_rules then Some "local_indexed_rule"
      else if List.mem_assoc name rules then Some "local_rule"
      else if List.mem_assoc name conversions then Some "local_conversion" else None in
    let rec mapper hidden =
      let expr self e = match e.Parsetree.pexp_desc with
        | Parsetree.Pexp_ident {txt=(Longident.Ldot _ as lid);_} ->
            let rec components = function
              | Longident.Lident name -> [name]
              | Longident.Ldot (base,name) ->
                  (match components base with [] -> [] | prefix -> prefix @ [name])
              | Longident.Lapply _ -> [] in
            (match components lid with
             | root::_ as parts when not(List.mem root hidden) ->
                 let name=String.concat "." parts in
                 (match getter name with
                  | None -> e
                  | Some lookup ->
                      let open Ast_helper in
                      let fn=Exp.ident (Location.mknoloc
                        (Longident.Ldot(Longident.Lident "Miz3_inline_scope",lookup))) in
                      Exp.apply ~loc:e.pexp_loc fn [Asttypes.Nolabel,Exp.constant (Const.string name)])
             | _ -> e)
        | Parsetree.Pexp_letmodule (name,value,body) ->
            let inner=mapper (Option.to_list name.txt @ hidden) in
            {e with pexp_desc=Parsetree.Pexp_letmodule
              (name,self.Ast_mapper.module_expr self value,inner.Ast_mapper.expr inner body)}
        | _ -> Ast_mapper.default_mapper.expr self e in
      {Ast_mapper.default_mapper with expr} in
    let m=mapper [] in
    Fun.protect ~finally:(fun () -> current:=prior; miz3_citation_scope:=scope) (fun () ->
      current:={facts;conversions;rules;indexed_rules;terms;term_arrays;fact_arrays};
      miz3_citation_scope := (function
        | Parsetree.Ptop_def items -> Parsetree.Ptop_def (m.structure m items)
        | other -> other);
      f ())
end;;
set_jrh_lexer;;

module Miz3_inline = struct
  open Miz3_inline_scope
  let on_checked = ref (fun (_:string) (_:thm) -> ())
  let trace_selected = ref (fun (_:string) -> false)
  let on_trace = ref (fun (_:string) (_:string) (_:thm) (_:miz3_trace list) -> ())
  let pending_trace = Hashtbl.create 8
  let trace_read id text read =
    if not (!trace_selected id) then read () else begin
      Hashtbl.remove pending_trace id;
      let th, trace = miz3_trace_proof read in
      Hashtbl.replace pending_trace id (text, trace);
      th
    end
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
  let check ?(native=false) ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?(facts=[]) id text = with_facts ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules facts (fun () -> with_parser (fun () ->
      !before_proof id;
      by_item_cache := undefined; just_cache := undefined;
      try trace_read id text (fun () -> (if native then miz3_native_thm_of_string else thm_of_string) text) with ex ->
        Printf.eprintf "Embedded Miz3 proof failed at %s\n%!" id; raise ex))
  let save id th =
    let trace = Hashtbl.find_opt pending_trace id in
    Hashtbl.remove pending_trace id;
    !on_checked id th;
    Miz3_import_facts.register id th;
    Option.iter (fun (text, steps) -> !on_trace id text th steps) trace;
    th
  let theorem ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text = save id (check ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text)
  let native_theorem ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text = save id (check ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts ~native:true id text)
  let open_theorem ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts count id text =
    let closed=check ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text in
    save id (Miz3_hol_recheck.restore_hypotheses count closed)
  let undisch_theorem ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text = open_theorem ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts 1 id text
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
  let prove ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts (goal,(id,text)) = restore goal id (check ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts id text)
  (* The ordinary HOL quotation supplies the thesis and all its free
     parameters. Parse only the written proof block in that environment. *)
  let prove_block ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?(facts=[]) (goal,(id,text)) = with_facts ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules facts (fun () -> with_parser (fun () ->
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
      let th = trace_read id text (fun () ->
        let _,errors,th=miz3_check_proof false [status,src,Have(goal,[],just)] in
        if errors<>(0,0,0) then failwith "invalid Miz3 proof block";
        th) in
      restore goal id th
    with ex -> Printf.eprintf "Embedded Miz3 proof failed at %s\n%!" id; raise ex))
  (* Keep the surrounding HOL88 or TAC_PROOF call and its original arguments. *)
  let tactic ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts (id,text) ((_,goal) as state) =
    ACCEPT_TAC (prove ?term_arrays ?fact_arrays ?terms ?conversions ?rules ?indexed_rules ?facts (goal,(id,text))) state
end;;

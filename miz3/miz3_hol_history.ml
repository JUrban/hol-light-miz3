(* Versioned references for replaying and checking shadowed HOL theorems.
   The observer supplies (source selector, theorem) in declaration order. *)
needs "miz3/miz3_of_hol_input.ml";;
needs "miz3/miz3_binding_log.ml";;

module Miz3_hol_history = struct
  open Miz3_hol_input
  open Parsetree

  type entry = {id:string; file:string; line:int; column:int; name:string;
                occurrence:int; order:int; theorem:thm}
  type history = {entries:(string,entry) Hashtbl.t; by_name:(string,entry list) Hashtbl.t}
  let selector file line column name occurrence =
    Printf.sprintf "@binding:%s:%d:%d:%s:%d" file line column name occurrence

  let of_bindings chronological =
    let entries = Hashtbl.create 2048 and by_name = Hashtbl.create 1024 in
    List.iteri (fun order (id,theorem) ->
      match List.rev (String.split_on_char ':' id) with
      | occ::name::col::ln::(_::_ as rest) when List.hd (List.rev rest) = "@binding" ->
          let file = String.concat ":" (List.tl (List.rev rest)) in
          let e = {id;file;line=int_of_string ln;column=int_of_string col;name;
                   occurrence=int_of_string occ;order;theorem} in
          if Hashtbl.mem entries id then invalid_arg ("duplicate selector " ^ id);
          Hashtbl.add entries id e;
          Hashtbl.replace by_name name (e::Option.value (Hashtbl.find_opt by_name name) ~default:[])
      | _ -> invalid_arg ("invalid HOL source selector " ^ id)) chronological;
    {entries;by_name}

  (* A later ML binding can shadow an earlier primitive definition. Recover
     that exact theorem from the kernel's own definition table. It has no
     Miz3 proof file to register as a historical proof prerequisite. *)
  let primitive_definition theorem =
    try
      let constant th = fst(dest_const(lhand(concl th))) in
      let name=constant theorem in
      let original=List.find (fun th -> constant th=name) (definitions ()) in
      if not(equals_thm original theorem) then None else
      let var="miz3_definition" in
      let apply f x=call (ident f) [x] in
      let lhs=apply "lhand" (apply "concl" (ident var)) in
      let symbol=apply "fst" (apply "dest_const" lhs) in
      let matches=Ast_helper.Exp.fun_ Asttypes.Nolabel None
        (Ast_helper.Pat.var (Location.mknoloc var)) (call (ident "=") [symbol;str name]) in
      let unit_value=Ast_helper.Exp.construct (Location.mknoloc (Longident.Lident "()")) None in
      let find=Ast_helper.Exp.ident (Location.mknoloc (Longident.Ldot(Longident.Lident "List","find"))) in
      Some(call find [matches;apply "definitions" unit_value])
    with Failure _ | Not_found -> None

  let original_definition theorem =
    (* A user-level definition may quantify its arguments or have an applied
       constant on the left. Reuse the exact theorem from HOL's definition
       package, including its quantifiers, if its OCaml name was rebound. *)
    try
      let head,_=strip_comb(lhs(snd(strip_forall(concl theorem)))) in
      let name=fst(dest_const head) in
      let original,lookup,args =
        try Miz3_import_facts.definition name,"definition",[str name]
        with Failure _ ->
          let digest=Digest.to_hex (Digest.string (Miz3_source_inventory.sequent theorem)) in
          Miz3_import_facts.definition_with_digest name digest,"definition_with_digest",
          [str name;str digest] in
      if not(equals_thm original theorem) then primitive_definition theorem else
      let lookup=Longident.Ldot(Longident.Lident "Miz3_import_facts",lookup) in
      Some(call (Ast_helper.Exp.ident(Location.mknoloc lookup)) args)
    with Failure _ -> primitive_definition theorem

  let prepare h entry filename b =
    (* Initializers of a simultaneous list or tuple binding see the preceding
       versions of all its components, even when a sibling is recorded first. *)
    let cutoff = if List.length b.names = 1 then entry.order else
      Hashtbl.fold (fun (l,c,n) sibling cutoff ->
        if sibling.rhs.pexp_loc <> b.rhs.pexp_loc then cutoff else
        match Hashtbl.find_opt h.entries (selector entry.file l c n entry.occurrence) with
        | Some e -> min cutoff e.order | None -> cutoff) (bindings filename) entry.order in
    let candidates = Hashtbl.create 4 in
    let gather self expr =
      (match expr.pexp_desc with
       | Pexp_ident {Location.txt=lid;_} ->
           let name = String.concat "." (Longident.flatten lid) in
           (match Hashtbl.find_opt h.by_name name with
            | Some ((latest::_::_) as versions) ->
                (match List.find_opt (fun e -> e.order < cutoff) versions with
                 | Some earlier when earlier.id <> latest.id ->
                     Hashtbl.replace candidates lid earlier
                 | _ -> ())
            | _ -> ())
       | _ -> ());
      Ast_iterator.default_iterator.expr self expr in
    let visit = {Ast_iterator.default_iterator with expr=gather} in
    visit.expr visit b.rhs;
    if Hashtbl.length candidates = 0 then b.rhs,[] else
    let env = !Toploop.toplevel_env in
    let typed = Typecore.type_expression env b.rhs in
    let refs = Hashtbl.create 8 in
    let locate self expr =
      (match expr.Typedtree.exp_desc with
       | Typedtree.Texp_ident(path,loc,_) ->
           (match Hashtbl.find_opt candidates loc.Location.txt with
            | None -> ()
            | Some e ->
                (try let outer,_ = Env.lookup_value ~use:false ~loc:loc.Location.loc loc.Location.txt env in
                     if Path.same outer path then Hashtbl.replace refs (expr.Typedtree.exp_loc,loc.Location.txt) e
                 with Env.Error _ | Not_found -> ()))
       | _ -> ());
      Tast_iterator.default_iterator.expr self expr in
    let walk = {Tast_iterator.default_iterator with expr=locate} in
    walk.expr walk typed;
    let used = ref [] in
    let replace self expr = match expr.pexp_desc with
      | Pexp_ident loc when Hashtbl.mem refs (expr.pexp_loc,loc.Location.txt) ->
          let e = Hashtbl.find refs (expr.pexp_loc,loc.Location.txt) in
          (match original_definition e.theorem with
           | Some lookup -> lookup
           | None ->
              if not (List.mem e.id !used) then used := e.id::!used;
              Miz3_import_facts.register e.id e.theorem;
              let getter = Ast_helper.Exp.ident (Location.mknoloc
                 (Longident.Ldot(Longident.Lident "Miz3_import_facts","get"))) in
              call getter [str e.id])
      | _ -> Ast_mapper.default_mapper.expr self expr in
    let mapper = {Ast_mapper.default_mapper with expr=replace} in
    let rhs = mapper.expr mapper b.rhs in rhs,List.rev !used

  let bind_local_facts h entry dependencies rhs =
    let bind (name,loc) (body,used) =
      let pos=loc.Location.loc_start in
      let short=Miz3_source_expression.local_name loc in
      let scoped=match List.rev(String.split_on_char '.' entry.name) with
        | _::enclosing -> String.concat "." (List.rev (short::enclosing))
        | [] -> short in
      let versions=Option.value (Hashtbl.find_opt h.by_name scoped) ~default:[] in
      let previous=List.find_opt (fun e -> e.file=entry.file && e.order<entry.order &&
        e.line=pos.Lexing.pos_lnum && e.column=pos.Lexing.pos_cnum-pos.Lexing.pos_bol) versions in
      match previous with
      | None -> failwith ("Missing earlier local proof " ^ short ^ " for " ^ entry.id)
      | Some e ->
          let value,used = match original_definition e.theorem with
            | Some lookup -> lookup,used
            | None ->
                Miz3_import_facts.register e.id e.theorem;
                let getter=Ast_helper.Exp.ident (Location.mknoloc
                  (Longident.Ldot(Longident.Lident "Miz3_import_facts","get"))) in
                call getter [str e.id],e.id::used in
          let pat=Ast_helper.Pat.var (Location.mknoloc name) in
          let binding=Ast_helper.Vb.mk pat value in
          Ast_helper.Exp.let_ Asttypes.Nonrecursive [binding] body,used in
    List.fold_right bind dependencies (rhs,[])

  (* Reuse the theorem values evaluated by the outer prove's eager tactic
     initializer. Each saved dependency must itself pass the separate reader. *)
  let reuse_eager_lemmas h entry expression =
    match Miz3_source_expression.eager_tactic expression with
    | None -> expression,[]
    | Some _ ->
        let captured=ref [] in
        let replace name loc _ _ =
          let p=loc.Location.loc_start in
          let line,column=p.pos_lnum,p.pos_cnum-p.pos_bol in
          let scope=List.rev (List.tl (List.rev (String.split_on_char '.' entry.name))) in
          let id=selector entry.file line column (String.concat "." (scope @ [name])) entry.occurrence in
          let local=Hashtbl.find h.entries id in
          if local.order>=entry.order then raise Not_found;
          captured:=local:: !captured;
          let getter=Ast_helper.Exp.ident (Location.mknoloc
            (Longident.Ldot(Longident.Lident "Miz3_import_facts","get"))) in
          call getter [str id] in
        (try
           let expression=Miz3_source_expression.initial_expression_proofs replace expression in
           List.iter (fun local -> Miz3_import_facts.register local.id local.theorem) !captured;
           expression,List.map (fun local -> local.id) !captured
         with Not_found -> expression,[])

  (* Some source modules keep the rule applied outside prove private. Try
     the original tactic on the closed form of the observed result. The
     ordinary reader and the source checker must still agree on its sequent. *)
  (* A private transformer can be written as a composition of named HOL
     rules. Resolve its defining expression at the preceding source binding. *)
  let private_transform entry filename fn =
    let scope,short=match List.rev(String.split_on_char '.' entry.name),fn.pexp_desc with
      | _::(_::_ as path),Pexp_ident {Location.txt=Longident.Lident n;_} ->
          String.concat "." (List.rev path),n
      | _ -> failwith "expected a module-local rule" in
    let name=scope ^ "." ^ short in
    let nearest=Hashtbl.fold (fun (line,col,other) b prior ->
      let pos=line,col in
      if other=name && pos<(entry.line,entry.column) &&
         Option.fold ~none:true ~some:(fun (at,_) -> at<pos) prior
      then Some(pos,b) else prior) (bindings filename) None in
    match nearest with
    | Some(_,b) when fst(arguments b.rhs [])="o" ->
        qualify_rhs ~source_opens:b.opens name b.rhs
    | _ -> failwith "no earlier rule composition"

  let source_input cite entry b expr =
    let expr = bind_local_initializers b expr in
    try qualify_rhs ~source_opens:b.opens entry.name expr with Env.Error _ as original ->
      match Hashtbl.find_opt Miz3_binding_log.private_inputs entry.id with
      | None -> raise original
      | Some resolve ->
          (try resolve cite expr with Env.Error _ | Not_found | Typecore.Error _ -> raise original)

  let wrapped_proof cite entry filename b source =
    let body=match arguments source [] with
      | "o",[_;fn;arg] when arguments fn []=("prove",[]) -> Some arg
      | _,[inner] -> (match arguments inner [] with
          | "prove",[arg] -> Some arg | _ -> None)
      | _ -> None in
    match body with
    | Some {pexp_desc=Pexp_tuple [goal;tactic];_} ->
        let qualify=source_input cite entry b in
        let _,steps=proof_steps (qualify goal) (qualify tactic) in
        let expected=concl(DISCH_ALL entry.theorem) in
        let replay () =
          try tree expected steps with Failure _ as ex ->
            match arguments (qualify tactic) [] with
            | ("REWRITE_TAC" | "SIMP_TAC" as head),[rules] when hyp entry.theorem<>[] ->
                (* The surrounding theorem rule turns implication premises into
                   assumptions. Make those available to the original rewrites. *)
                let label=(if head="REWRITE_TAC" then "ASM_REWRITE_TAC" else "ASM_SIMP_TAC") ^
                          " (" ^ text rules ^ ")" in
                tree expected [Tac("REPEAT DISCH_TAC",REPEAT DISCH_TAC);
                               Tac(quoted_tactic label,exec_tactic label)]
            | _ -> raise ex in
        let written=try tactic_sketch (replay ()) with Failure _ ->
          let fn=match arguments source [] with
            | "o",[fn;_;_] -> private_transform entry filename fn
            | _ -> failwith "no original composition" in
          let authored=qualify goal in
          let rec discharge n tm expr =
            if n=0 then expr else let p,q=dest_imp tm in
            let quoted=call (ident "parse_term") [str (string_of_term (miz3_printable_term p))] in
            call (ident "DISCH") [quoted;discharge (n-1) q expr] in
          let result=discharge (List.length(hyp entry.theorem)) expected (call fn [ident "th"]) in
          let code="SUBGOAL_THEN (" ^ text authored ^ ") (fun th -> ACCEPT_TAC (" ^ text result ^ "))" in
          let step=Tac(quoted_tactic code,exec_tactic code) in
          tactic_sketch (tree expected (step::steps)) in
        (match written with
         | Sketch(_,step) when hyp entry.theorem<>[] -> Sketch("UNDISCH",step)
         | other -> other)
    | _ -> failwith "no source tactic under this theorem rule"

  (* An array can store computed applications of primitive definitions. Use
     the kernel equation only if applying it to the actual arguments and
     beta-reducing its right side reproduces the entire observed theorem. *)
  let indexed_definition source theorem =
    match source.pexp_desc with
    | Pexp_apply({pexp_desc=Pexp_ident {txt=Longident.Ldot(Longident.Lident "Array","get");_};_},
                 [Asttypes.Nolabel,_;Asttypes.Nolabel,_]) when hyp theorem=[] ->
        let head,args=strip_comb(lhs(concl theorem)) in
        if args=[] then raise Not_found;
        let name=fst(dest_const head) in
        let def=Miz3_import_facts.basic_definition name in
        let instantiate th arg =
          let th=AP_THM th arg in
          let body=rhs(concl th) in
          if is_comb body && is_abs(rator body) then TRANS th (BETA_CONV body) else th in
        if not(equals_thm (List.fold_left instantiate def args) theorem) then raise Not_found;
        let label=Printf.sprintf "PURE_REWRITE_TAC [Miz3_import_facts.basic_definition %S]" name in
        let tac=PURE_REWRITE_TAC [def] in
        tactic_sketch (Prooftree(([],concl theorem),(label,tac),[]))
    | _ -> raise Not_found

  (* Some sealed modules construct a numeric goal from private OCaml
     values. The observed HOL sequent can still be proved from the
     mathematical definitions of its constants. *)
  let private_numeric_identity theorem =
    let goal=concl theorem in
    if hyp theorem<>[] || not(is_eq goal) || type_of(lhs goal)<>`:num` then raise Not_found;
    let names=map (fst o dest_const) (find_terms
      (fun tm -> is_const tm && type_of tm=`:num->num`) goal) |> setify in
    let definitions=List.filter_map (fun name ->
      if List.mem name ["NUMERAL";"BIT0";"BIT1";"SUC";"PRE"] then None else
      try Some(name,Miz3_import_facts.basic_definition name)
      with Not_found -> None) names in
    if definitions=[] then raise Not_found;
    let uses=List.map (fun (name,_) -> Printf.sprintf "Miz3_import_facts.basic_definition %S" name) definitions in
    let label="REWRITE_TAC [" ^ String.concat "; " uses ^ "]" in
    let rules=map snd definitions in
    try tactic_sketch (tree goal [Tac(quoted_tactic label,REWRITE_TAC rules);
                                  Tac("CONV_TAC NUM_RING",CONV_TAC NUM_RING)])
    with Failure _ ->
      (* Generated goals may contain the raw zero term outside NUMERAL.
         Normalize the private digits using the corresponding raw rules. *)
      let raw=["NUMERAL",NUMERAL; "ARITH_SUC",ARITH_SUC; "ARITH_PRE",ARITH_PRE;
               "ARITH_ADD",ARITH_ADD; "ARITH_ZERO",ARITH_ZERO;
               "DENUMERAL MULT_CLAUSES",DENUMERAL MULT_CLAUSES] in
      let render raw =
        let code="REWRITE_TAC [" ^ String.concat "; " (uses @ map fst raw) ^ "]" in
        tactic_sketch (tree goal [Tac(quoted_tactic code,REWRITE_TAC (rules @ map snd raw))]) in
      let full=render raw in
      snd (List.fold_left (fun (rules,proof) (name,_) ->
        let shorter=List.filter (fun (label,_) -> label<>name) rules in
        try shorter,render shorter with Failure _ -> rules,proof) (raw,full) raw)

  let import h ~root ~at id =
    let entry = Hashtbl.find h.entries id in
    let filename = Filename.concat root entry.file in
    let b = binding filename entry.line entry.column entry.name in
    let current = !Toploop.toplevel_env and reader_rewrites = basic_rewrites ()
    and reader_congs = basic_congs () in
    let imported,deps = at id (fun () -> with_values ~reader_rewrites ~reader_congs current (fun () ->
      let source=input_expression b in
      (* A sealed module can hide the terms used to name a primitive
         definition. Its exact returned theorem is in the kernel registry.
         Preserve the declaration and its original initializer. *)
      match arguments source [] with
      | "new_basic_definition",[_] when b.layout=Single &&
            List.exists (fun th -> th==entry.theorem) (definitions ()) ->
          Declaration("new_basic_definition",text source),[]
      | _ ->
      let cited=ref [] in
      let cite loc name =
        let p=loc.Location.loc_start in
        let line,column=p.pos_lnum,p.pos_cnum-p.pos_bol in
        let versions=Hashtbl.find h.by_name name in
        let earlier=List.find (fun e -> e.file=entry.file && e.line=line && e.column=column &&
          e.occurrence=entry.occurrence && e.order<entry.order &&
          (e.line,e.column)<(entry.line,entry.column)) versions in
        match original_definition earlier.theorem with
        | Some expression -> expression
        | None ->
            Miz3_import_facts.register earlier.id earlier.theorem;
            cited:=earlier.id:: !cited;
            let getter=Ast_helper.Exp.ident (Location.mknoloc
              (Longident.Ldot(Longident.Lident "Miz3_import_facts","get"))) in
            call getter [str earlier.id] in
      let ordinary () =
      (* Typecheck the original module expression with its earlier local
         theorems in scope, just as they were at the source position. *)
      let source,eager = reuse_eager_lemmas h entry source in
      let scoped,locals = bind_local_facts h entry b.local_deps source in
      let rhs = source_input cite entry b scoped in
      let rhs,deps = prepare h entry filename {b with rhs=rhs} in
      let section_hyps=Option.value (Hashtbl.find_opt Miz3_binding_log.section_hypotheses entry.id) ~default:[] in
      import_rhs ~section_hyps ~file:filename ~occurrence:entry.occurrence ~stock:entry.theorem b rhs,
      List.sort_uniq compare (!cited @ eager @ locals @ deps) in
      try ordinary () with (Env.Error _ | Failure _) as ex ->
        cited:=[];
        try indexed_definition source entry.theorem,[] with Failure _ | Not_found | Noparse ->
        try let sketch=wrapped_proof cite entry filename b source in sketch,List.sort_uniq compare !cited
        with Failure _ | Noparse | Env.Error _ ->
          if not(Hashtbl.mem Miz3_binding_log.private_inputs id) then raise ex;
          try private_numeric_identity entry.theorem,[] with Failure _ | Not_found | Noparse -> raise ex)) in
    (match imported with
     | Sketch("UNDISCH",(_,_,Have(t,_,_))) when
         hyp entry.theorem <> [] && aconv (concl (DISCH_ALL entry.theorem)) t -> ()
     | Sketch(_,(_,_,Have(t,_,_))) when hyp entry.theorem = [] && aconv (concl entry.theorem) t -> ()
     | Native _ | Declaration _ -> ()
     | _ -> failwith ("Miz3 import changed the historical sequent " ^ id));
    imported,deps
end;;

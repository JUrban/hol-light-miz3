(* Byte offsets in the original file, from HOL Light's own OCaml parser. *)
needs "miz3/miz3_of_hol_input.ml";;
module Miz3_source_spans = struct
  open Parsetree
  open Miz3_hol_input
  let rec shape p = match p.ppat_desc with
    | Ppat_var n -> n.Location.txt
    | Ppat_tuple ps -> "(" ^ String.concat "," (List.map shape ps) ^ ")"
    | Ppat_constraint(p,_) -> shape p
    | _ -> (match list_vars p with
            | Some names -> "[" ^ String.concat ";" (List.map (fun x -> x.Location.txt) names) ^ "]"
            | None -> "?")
  let span e = e.pexp_loc.Location.loc_start.Lexing.pos_cnum,e.pexp_loc.Location.loc_end.Lexing.pos_cnum

  (* Record the proof returned by a binding without changing the enclosing
     span used by source-prefix replay. A tuple can return separate eager
     initializers. A single theorem can return the proof following local lets. *)
  let returned_proof b =
    let variable e = match e.pexp_desc with
      | Pexp_ident {Location.txt=Longident.Lident n;_} -> Some n
      | _ -> None in
    let rec follow earlier e = match e.pexp_desc with
      | Pexp_let(Asttypes.Nonrecursive,bs,body) -> follow (List.rev_append bs earlier) body
      | Pexp_tuple es when List.map variable es=List.map Option.some b.names &&
                           List.length (List.sort_uniq String.compare b.names)=List.length b.names ->
          let name=List.nth b.names b.index in
          List.find_map (fun v ->
            let names,has_module=Miz3_source_expression.pattern_bindings v.pvb_pat in
            if has_module then Some None
            else if List.mem name names then
              Some (if List.for_all (fun n -> List.mem n b.names) names then Some v else None)
            else None) earlier |> Option.join
      | _ -> None in
    let rec terminal e = match e.pexp_desc with
      | Pexp_let(Asttypes.Nonrecursive,_,body) -> terminal body
      | _ -> e in
    match b.layout with
    | Tuple -> Option.map (fun inner -> inner.pvb_pat,inner.pvb_expr) (follow [] b.rhs)
    | Single ->
        let body=terminal b.rhs in
        if body==b.rhs || not(Miz3_source_expression.direct_proof body) then None
        else Some(b.pattern,body)
    | _ -> None

  let write root files output =
    let oc = open_out_bin output in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      List.iter (fun file ->
        try Hashtbl.iter (fun (line,col,name) b ->
          let source =
            if Miz3_source_expression.is_local_name name then
              Option.value (Miz3_source_expression.local_proof_body Miz3_source_expression.Names.empty b.rhs) ~default:b.rhs
            else b.rhs in
          let write_span prefix pattern source =
            let start,stop = span source in
            let a,z = match arguments source [] with
              | "TAC_PROOF",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_tuple [asl;_];_};t];_}]
                  when list_items asl=Some [] -> span t
              | "prove_thm",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_constant(Pconst_string _);_};_;t];_}]
              | ("prove"|"PROVE"|"prove_by_refinement"),[{pexp_desc=Pexp_tuple [_;t];_}]
              | "time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
                        {pexp_desc=Pexp_tuple [_;t];_}] -> span t
              | _ -> -1,-1 in
            let a,z = if start<=a && z<=stop then a,z else -1,-1 in
            Printf.fprintf oc "%s%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%s\n"
              prefix file line col name start stop a z (shape pattern);
            match Miz3_source_expression.eager_tactic source with
            | Some(lemmas,tail) ->
                let first,last=span tail in
                let sites=List.map (fun b -> fst (span b.pvb_expr) |> string_of_int) lemmas in
                Printf.fprintf oc "!\ttactic-tail\t%s\t%d\t%d\t%d\t%d\t%s\n"
                  file start stop first last (String.concat "," sites)
            | None -> () in
          write_span "" b.pattern source;
          Option.iter (fun (pattern,inner) ->
            let start,stop=span source in
            let prefix=Printf.sprintf "!\tforwarded\t%d\t%d\t" start stop in
            if span inner<>(start,stop) then write_span prefix pattern inner) (returned_proof b))
          (bindings (Filename.concat root file))
        with ex -> Printf.fprintf oc "!\t%s\t%s\n" file (Printexc.to_string ex)) files)
end;;

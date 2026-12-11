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
  let write root files output =
    let oc = open_out_bin output in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      List.iter (fun file ->
        try Hashtbl.iter (fun (line,col,name) b ->
          let source =
            if Miz3_source_expression.is_local_name name then
              Option.value (Miz3_source_expression.local_proof_body Miz3_source_expression.Names.empty b.rhs) ~default:b.rhs
            else b.rhs in
          let start,stop = span source in
          let a,z = match arguments source [] with
            | "TAC_PROOF",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_tuple [asl;_];_};t];_}]
                when list_items asl=Some [] -> span t
            | "prove_thm",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_constant(Pconst_string _);_};_;t];_}]
            | ("prove"|"PROVE"|"prove_by_refinement"),[{pexp_desc=Pexp_tuple [_;t];_}]
            | "time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
                      {pexp_desc=Pexp_tuple [_;t];_}] -> span t
            | _ -> -1,-1 in
          Printf.fprintf oc "%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%s\n"
            file line col name start stop a z (shape b.pattern);
          match Miz3_source_expression.eager_tactic source with
          | Some(lemmas,tail) ->
              let first,last=span tail in
              let sites=List.map (fun b -> fst (span b.pvb_expr) |> string_of_int) lemmas in
              Printf.fprintf oc "!\ttactic-tail\t%s\t%d\t%d\t%d\t%d\t%s\n"
                file start stop first last (String.concat "," sites)
          | None -> ())
          (bindings (Filename.concat root file))
        with ex -> Printf.fprintf oc "!\t%s\t%s\n" file (Printexc.to_string ex)) files)
end;;

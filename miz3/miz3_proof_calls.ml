(* Inventory explicit source calls without running an ML expression. *)
needs "miz3/miz3_of_hol_input.ml";;
module Miz3_proof_calls = struct
  open Parsetree
  let scan_with parse root files output =
    let oc=open_out_bin output in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () -> List.iter (fun file ->
      let rows=Buffer.create 2048 and owner=ref [] in
      let bindings self b =
        let saved= !owner in
        (match b.pvb_pat.ppat_desc with
         | Ppat_var name -> owner:=name.Location.txt::saved
         | _ -> ());
        Fun.protect ~finally:(fun () -> owner:=saved) (fun () -> Ast_iterator.default_iterator.value_binding self b) in
      let expression self e =
        (match Miz3_hol_input.arguments e [] with
         | ("prove"|"PROVE"),[{pexp_desc=Pexp_tuple [_;_];_}]
         | "time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
                   {pexp_desc=Pexp_tuple [_;_];_}] ->
             let loc=e.pexp_loc in Printf.bprintf rows "%s\t%d\t%d\t%s\n" file
               loc.Location.loc_start.Lexing.pos_cnum loc.Location.loc_end.Lexing.pos_cnum
               (String.concat "/" (List.rev !owner))
         | _ -> ()); Ast_iterator.default_iterator.expr self e in
      let visitor={Ast_iterator.default_iterator with expr=expression;value_binding=bindings} in
      try let channel=open_in_bin (Filename.concat root file) in
        Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
          let lex=Lexing.from_channel channel in Location.init lex file;
          List.iter (function Ptop_def st -> visitor.structure visitor st | _ -> ()) (parse lex));
        Printf.fprintf oc "@\t%s\n" file; Buffer.output_buffer oc rows
      with ex -> Printf.fprintf oc "!\t%s\t%s\n" file (Printexc.to_string ex)) files)
  let scan root files output = scan_with !Toploop.parse_use_file root files output
  let scan_ocaml root files output = scan_with Parse.use_file root files output
end;;

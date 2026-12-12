(* Per-binding native proof production and verification on a loaded HOL development. *)
needs "miz3/miz3_hol_history.ml";;
needs "miz3/miz3_hol_recheck.ml";;
unset_jrh_lexer;;

module Miz3_hol_batch = struct
  open Miz3_hol_history

  include Miz3_hol_jobs
  let original_native = ref (fun (_:string) (_:thm) -> false)
  let at_native = ref (fun (_:string) f -> f ())
  (* Commit the original sequent before publishing its result. An interrupted
     batch can then replay each completed proof without reproducing it. *)
  let record_sequent base e =
    let path=base ^ ".sequent" and expected=Miz3_hol_recheck.sequent e.theorem in
    if not(Sys.file_exists path) then write path expected
    else if Miz3_hol_recheck.read path<>expected then
      failwith ("mismatched original sequent for " ^ e.id)

  let receipt dir e status info deps =
    let base=Filename.concat dir (key e.id) in
    record_sequent base e;
    write (base ^ ".tsv")
      (String.concat "\t" [e.id;status;cell info;String.concat "|" deps] ^ "\n")

  let index dir entries =
    let rows = Buffer.create 65536 and checked = Buffer.create 65536 in
    let ordered = List.sort (fun a b -> compare a.order b.order) entries in
    List.iter (fun e ->
      let base = Filename.concat dir (key e.id) in
      let row = Miz3_hol_recheck.read (base ^ ".tsv") in
      Buffer.add_string rows row;
      match String.split_on_char '\t' row with
      | id::status::_ when id=e.id ->
          record_sequent base e;
          if status="checked" then Buffer.add_string checked row
      | _ -> failwith ("mismatched receipt for " ^ e.id)) ordered;
    write (Filename.concat dir "results.tsv") (Buffer.contents rows);
    write (Filename.concat dir "checked.tsv") (Buffer.contents checked)

  let run_one history root at dir e =
    let deps = ref [] and phase = ref "source" in
    try
      let previous= !Miz3_hol_input.on_structured_fallback in
      Miz3_hol_input.on_structured_fallback := (fun reason ->
        write (Filename.concat dir (key e.id ^ ".presentation.txt")) (cell reason ^ "\n"));
      let imported,used=Fun.protect
        ~finally:(fun () -> Miz3_hol_input.on_structured_fallback := previous)
        (fun () -> import history ~root ~at e.id) in
      deps := used;
      match imported with
      | Miz3_hol_input.Declaration(head,_) -> receipt dir e "declaration" head used
      | (Miz3_hol_input.Sketch _ | Miz3_hol_input.Native _) ->
        phase := "print";
        let kind,txt = match imported with
          | Miz3_hol_input.Sketch(kind,st) -> kind,string_of_miz3_theorem st
          | Miz3_hol_input.Native text -> "upstream-miz3",text
          | _ -> assert false in
        let prefix = Filename.concat dir (key e.id) in
        write (prefix ^ ".miz") txt;
        if kind<>"upstream-miz3" then write (prefix ^ ".exported.tsv")
          (Printf.sprintf "%s\t%s\t%s\n" e.id (Digest.to_hex(Digest.string txt))
            (Digest.to_hex(Digest.string(Miz3_hol_recheck.sequent e.theorem))));
        phase := "check";
        if kind="upstream-miz3" && used=[] && hyp e.theorem=[] &&
           !original_native e.id e.theorem then
          receipt dir e "checked" "upstream-miz3,checked-at-original-binding" []
        else begin
        let open_rule=kind="UNDISCH" in
        let count = List.length (hyp e.theorem) in
        let statement=if open_rule then Miz3_hol_recheck.closed_statement e.theorem else concl e.theorem in
        (* Upstream quotations may derive their statement from a sequence
           of "thus" steps. In both formats compare the whole kernel sequent. *)
        let inspect () =
          let parsed = parse_proof txt in
          let header = kind="upstream-miz3" ||
            List.exists (function _,_,Have(t,_,_) -> aconv t statement | _ -> false) parsed in
          header,check_proof parsed in
        let header,(steps,(a,b,c),th) = if kind="upstream-miz3" then
          !at_native e.id (fun () -> miz3_native_quotation inspect) else inspect () in
        if header && (a,b,c)=(0,0,0) && hyp th=[] &&
           Miz3_hol_recheck.sequent (if open_rule then Miz3_hol_recheck.restore_hypotheses count th else th)=Miz3_hol_recheck.sequent e.theorem
        then begin
          let flags=if !Miz3_hol_input.changed_fixity then ["source-and-reader-grammar"] else [] in
          if open_rule then write (prefix ^ ".rule")
            (if count=1 then "UNDISCH\n" else Printf.sprintf "UNDISCH %d\n" count);
          receipt dir e "checked" (String.concat "," (if open_rule || kind="upstream-miz3" || String.starts_with ~prefix:"readable-" kind then kind::flags else flags)) used
        end
        else begin
          write (prefix ^ ".diagnostic") (string_of_src 0 (src_of_steps steps));
          receipt dir e "check_failed" (Printf.sprintf "header=%b errors=%d,%d,%d" header a b c) used
        end
        end
    with Env.Error err -> receipt dir e (!phase ^ "_failed") (Format.asprintf "%a" Env.report_error err) !deps
       | ex -> receipt dir e (!phase ^ "_failed") (Printexc.to_string ex) !deps

  let run ~jobs ~seconds ~history ~root ~at ~dir entries =
    mkdir dir;
    let pending = List.filter (fun e -> not (Sys.file_exists
      (Filename.concat dir (key e.id ^ ".tsv")))) entries in
    Miz3_hol_jobs.run ~jobs ~seconds ~work:(run_one history root at dir)
      ~failed:(fun e status info -> receipt dir e status info []) pending
end;;
set_jrh_lexer;;

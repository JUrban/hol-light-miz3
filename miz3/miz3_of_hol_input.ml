(* An additional HOL Light input reader for Wiedijk's miz3_of_hol.ml.
   HOL's own parser retains quotations, string arguments and lexical bindings.
   The proof tree, proof steps, labels and pretty-printer are upstream Miz3. *)

needs "miz3/miz3_readable_list.ml";;
needs "miz3/miz3_parse_scope.ml";;
needs "miz3/miz3_source_expression.ml";;

module Miz3_input_values = struct
  let result : (term * script_step list) option ref = ref None
  let refinements : (term * script_step list list) option ref = ref None
  let recurrence_certificate : (term * term list) option ref = ref None
  let store_recurrence_certificate value = recurrence_certificate := Some value
  (* Section variables can fix types and stay free in the original theorem. *)
  let section_statement names goal =
    let vars=frees goal in
    let named name=List.find (fun v -> fst(dest_var v)=name) vars in
    list_mk_forall (List.map named names,goal)
  let store_refinements goal steps = refinements := Some(goal,steps)
  let exception_text : string option ref = ref None
  let protect f = try f () with ex ->
    exception_text := Some (Printexc.to_string ex); raise ex
  let leaf text tactic = [Tac(text,tactic)]
  let parallel head branches = head @ [Par branches]
  let store goal steps = result := Some(goal,steps)
  let readable goal name tactic script =
    let source = Printf.sprintf "%s %S" name script in
    store goal (leaf source (tactic script))
  let rule text th = store (concl th) (leaf text (MIZ3_HOL_RULE th))
  let refinement_tail hook label =
    let labels = leaf "LABEL_ALL_TAC" label in
    if hook == ALL_TAC then labels else Tac("!EVERY_STEP_TAC",hook)::labels
end;;

module Miz3_hol_input = struct
  open Parsetree
  open Ast_helper
  open Asttypes

  type layout = Single | Tuple | Fixed_list | Split_list
  type binding = {rhs:expression; pattern:pattern; index:int; names:string list; layout:layout;
                  transcript:(expression * expression list) option;
                  local_deps:(string * Location.t) list;
                  local_initializers:(string * expression) list; opens:Longident.t list}
  type imported = Sketch of string * step | Native of string | Declaration of string * string
  let files = Hashtbl.create 32

  let rec list_vars p = match p.ppat_desc with
    (* An alias for the entire theorem list stays bound by the source pattern.
       Only the individual theorem positions belong in its reconstructed RHS. *)
    | Ppat_alias(inner,_) | Ppat_constraint(inner,_) -> list_vars inner
    | Ppat_construct({Location.txt=Longident.Lident "[]";_},None) -> Some []
    | Ppat_construct({Location.txt=Longident.Lident "::";_},
        Some([],{ppat_desc=Ppat_tuple [h;t];_})) ->
        let name=match h.ppat_desc with
          | Ppat_var n -> Some n
          | Ppat_any -> Some (Location.mkloc "_" h.ppat_loc)
          | _ -> None in
        Option.bind name (fun n -> Option.map (fun ns -> n::ns) (list_vars t))
    | _ -> None

  let read file =
    let table = Hashtbl.create 128 in
    let local scope opened name loc dependencies rhs =
      let pos=loc.Location.loc_start in
      let pattern=Pat.var ~loc (Location.mkloc name loc) in
      let local_deps,local_initializers=List.partition_map (function
        | n,Miz3_source_expression.Proof l -> Either.Left(n,l)
        | n,Miz3_source_expression.Closed_expression e -> Either.Right(n,e)) dependencies in
      Hashtbl.replace table (pos.Lexing.pos_lnum,pos.Lexing.pos_cnum-pos.Lexing.pos_bol,String.concat "." (scope @ [name]))
        {rhs;pattern;index=0;names=[name];layout=Single;transcript=None;local_deps;local_initializers;opens=opened};
      rhs in
    let unit_arg = function
      | {pexp_desc=Pexp_construct({Location.txt=Longident.Lident "()";_},None);_} -> true
      | _ -> false in
    let rec scan scope active opened items = List.iter (fun item ->
      let before = !active in
      active := (match item.pstr_desc with
        | Pstr_eval(e,_) -> (match Miz3_source_expression.call e [],before with
            | (("g"|"interactive_goal"),[_]),_ -> Some(e,[])
            | (("e"|"interactive_proof"),[_]),Some(goal,steps) -> Some(goal,e::steps)
            | ("b",[u]),Some(goal,_::steps) when unit_arg u -> Some(goal,steps)
            | ("p",[u]),state when unit_arg u -> state
            | _ -> None)
        | _ -> None);
      match item.pstr_desc with
      | Pstr_open {popen_expr={pmod_desc=Pmod_ident lid;_};_} -> opened := lid.txt::!opened
      | Pstr_eval(e,_) when scope=[] ->
          let record=local scope !opened in
          ignore(Miz3_source_expression.initial_expression_proofs ~source_form:true ~terminal:record
            ~argument_proofs:record record e)
      | Pstr_value (_,bindings) -> List.iter (fun b ->
          let record=local scope !opened in
          ignore(Miz3_source_expression.initial_local_proofs ~source_form:true ~terminal:record
            ~deferred:record ~argument_proofs:record record b);
          let transcript = match Miz3_source_expression.call b.pvb_expr [],before with
            | ("top_thm",[u]),Some(goal,(_::_ as steps)) when unit_arg u ->
                Some(goal,List.rev steps)
            | _ -> None in
          let rec tuple_vars p = match p.ppat_desc with
            | Ppat_var n -> [n] | Ppat_tuple ps -> List.concat_map tuple_vars ps
            | _ -> [] in
          let layout,vs = match b.pvb_pat.ppat_desc with
            | Ppat_var n -> Single,[n]
            | Ppat_tuple [front;{ppat_desc=Ppat_var last;_}]
                when Option.is_some (list_vars front) ->
                Split_list,Option.get (list_vars front) @ [last]
            | Ppat_tuple _ -> Tuple,tuple_vars b.pvb_pat
            | _ -> Fixed_list,Option.value (list_vars b.pvb_pat) ~default:[] in
          let names = List.map (fun v -> v.Location.txt) vs in
          List.iteri (fun index v -> if v.Location.txt <> "_" then
            let name = String.concat "." (scope @ [v.Location.txt]) in
            let pos = v.Location.loc.Location.loc_start in
            Hashtbl.replace table (pos.Lexing.pos_lnum,pos.Lexing.pos_cnum-pos.Lexing.pos_bol,name)
              {rhs=b.pvb_expr;pattern=b.pvb_pat;index;names;layout;transcript;local_deps=[];local_initializers=[];opens= !opened}) vs) bindings
      | Pstr_module b -> (match b.pmb_name.Location.txt with
          | Some name -> scan_module (scope @ [name]) !opened b.pmb_expr | None -> ())
      | _ -> ()) items
    and scan_module scope opened m = match m.pmod_desc with
      | Pmod_structure items -> scan scope (ref None) (ref opened) items
      | Pmod_constraint (inner,_) -> scan_module scope opened inner
      | _ -> () in
    let ch = open_in_bin file in
    Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      let buf = Lexing.from_channel ch in
      Location.init buf file;
      let active = ref None and opened = ref [] in
      List.iter (function Ptop_def st -> scan [] active opened (Miz3_source_expression.rewrite st)
                        | _ -> active := None) (Miz3_source_expression.read_source buf));
    table

  (* Retain the real RHS for source offsets. Resolve historical tactic names
     in the original interactive expressions before compiling them. *)
  let input_expression b = match b.transcript with
    | None -> b.rhs
    | Some(goal,steps) -> Exp.tuple ~loc:b.rhs.pexp_loc (goal::steps)

  let bindings file = match Hashtbl.find_opt files file with
    | Some b -> b
    | None -> let b = read file in Hashtbl.add files file b; b

  (* A file can give an existing conversion a local name. Require a direct
     source alias and the same OCaml function in the theorem's environment. *)
  let conversion_alias file rhs = match rhs.pexp_desc with
    | Pexp_apply(({pexp_desc=Pexp_ident {Location.txt=Longident.Lident head;_};_} as f),args) ->
        let value name =
          let path,_ = Env.lookup_value ~use:false ~loc:Location.none
            (Longident.Lident name) !Toploop.toplevel_env in
          Toploop.eval_value_path !Toploop.toplevel_env path in
        let alias = Hashtbl.fold (fun (_,_,name) (b:binding) found ->
          let pos = b.rhs.pexp_loc.Location.loc_end.Lexing.pos_cnum in
          if name=head && pos<=rhs.pexp_loc.Location.loc_start.Lexing.pos_cnum &&
             (match found with None -> true | Some(other,_) -> other<pos)
          then Some(pos,b) else found) (bindings file) None in
        (match alias with
         | Some(_,{layout=Single;rhs={pexp_desc=Pexp_ident ({Location.txt=Longident.Lident target;_} as id);_};_})
             when String.ends_with ~suffix:"_CONV" target ->
             (try if value head == value target then
                Some {rhs with pexp_desc=Pexp_apply({f with pexp_desc=Pexp_ident id},args)}
              else None with Env.Error _ | Not_found -> None)
         | _ -> None)
    | _ -> None

  let ident s = Exp.ident (Location.mknoloc (Longident.Lident s))
  (* Read a theorem inside a module as it was written there, and make its
     module-local references explicit for a standalone by-clause. Compiler
     paths distinguish these references from locals introduced by let/fun. *)
  let qualify_rhs ?(source_opens=[]) name rhs =
    match List.rev (String.split_on_char '.' name) with
    | _::(_::_ as enclosing) ->
        let env = !Toploop.toplevel_env in
        let modules = List.rev enclosing in
        let rec opens prefix env = function
          | [] -> env
          | m::rest ->
              let prefix = prefix @ [m] in
              let lid = Option.get (Longident.unflatten prefix) in
              let p,_ = Env.lookup_module ~use:false ~loc:Location.none lid env in
              match Env.open_signature Override p env with
              | Ok env' -> opens prefix env' rest | Error _ -> failwith ("cannot open " ^ m) in
        let module_env = opens [] env modules in
        let opened = lazy (List.fold_right (fun lid env ->
          let path,_=Env.lookup_module ~use:false ~loc:Location.none lid env in
          match Env.open_signature Override path env with
          | Ok env' -> env' | Error _ -> failwith "cannot recover a lexical open")
          source_opens module_env) in
        (* An open inside a module is absent from its exported signature.
           Fill only the specific unbound occurrence reported by the compiler.
           Require its qualified identifier to resolve to the same OCaml value. *)
        let rec type_source expr =
          try expr,Typecore.type_expression module_env expr with
          | Env.Error(Env.Lookup_error(loc,_,reason)) as ex when source_opens<>[] ->
              let id,lid=match reason with
                | Env.Unbound_value((Longident.Lident _ as id),_) ->
                    let path,_=Env.lookup_value ~use:false ~loc id (Lazy.force opened) in
                    let lid=match Longident.unflatten (String.split_on_char '.' (Path.name path)) with
                      | Some (Longident.Ldot _ as lid) -> lid | _ -> raise ex in
                    let outer,_=Env.lookup_value ~use:false ~loc lid env in
                    if not(Path.same path outer) then raise ex;
                    id,lid
                | Env.Unbound_constructor(Longident.Lident name as id) ->
                    let lookup lid context=Env.lookup_constructor ~use:false ~loc Env.Positive lid context in
                    let wanted=(lookup id (Lazy.force opened)).Types.cstr_uid in
                    if not(Types.Uid.for_actual_declaration wanted) then raise ex;
                    let qualified origin = try
                      let path,_=Env.lookup_module ~use:false ~loc origin (Lazy.force opened) in
                      Option.bind (Longident.unflatten (String.split_on_char '.' (Path.name path)))
                        (fun prefix -> let lid=Longident.Ldot(prefix,name) in
                          if Types.Uid.equal wanted (lookup lid env).Types.cstr_uid then Some lid else None)
                      with Env.Error _ | Not_found -> None in
                    (match List.find_map qualified source_opens with
                     | Some lid -> id,lid | None -> raise ex)
                | _ -> raise ex in
              let replaced=ref false in
              let matches actual=actual.Location.loc=loc && actual.Location.txt=id in
              let rewrite actual=replaced:=true; {actual with Location.txt=lid} in
              let expr_item self e=match e.pexp_desc with
                | Pexp_ident actual when matches actual -> {e with pexp_desc=Pexp_ident(rewrite actual)}
                | Pexp_construct(actual,arg) when matches actual ->
                    {e with pexp_desc=Pexp_construct(rewrite actual,arg)}
                | _ -> Ast_mapper.default_mapper.expr self e in
              let pat_item self p=match p.ppat_desc with
                | Ppat_construct(actual,arg) when matches actual ->
                    {p with ppat_desc=Ppat_construct(rewrite actual,arg)}
                | _ -> Ast_mapper.default_mapper.pat self p in
              let m={Ast_mapper.default_mapper with expr=expr_item;pat=pat_item} in
              let next=m.expr m expr in
              if not !replaced then raise ex else type_source next in
        let rhs,typed=type_source rhs in
        let refs = Hashtbl.create 8 in
        let visit self e =
          (match e.Typedtree.exp_desc with
           | Typedtree.Texp_ident((Path.Pdot _ as path),loc,_) ->
               (match Longident.unflatten (String.split_on_char '.' (Path.name path)) with
                | Some lid when lid <> loc.Location.txt ->
                    (try let outer,_ = Env.lookup_value ~use:false ~loc:loc.Location.loc lid env in
                         if Path.same outer path then Hashtbl.replace refs (e.Typedtree.exp_loc,loc.Location.txt) lid
                     with Env.Error _ | Not_found -> ())
                | _ -> ())
           | _ -> ()); Tast_iterator.default_iterator.expr self e in
        let t = {Tast_iterator.default_iterator with expr=visit} in t.expr t typed;
        let replace self e = match e.pexp_desc with
          | Pexp_ident loc when Hashtbl.mem refs (e.pexp_loc,loc.Location.txt) ->
              {e with pexp_desc=Pexp_ident {loc with Location.txt=Hashtbl.find refs (e.pexp_loc,loc.Location.txt)}}
          | _ -> Ast_mapper.default_mapper.expr self e in
        let mapper = {Ast_mapper.default_mapper with expr=replace} in mapper.expr mapper rhs
    | _ -> rhs
  let call fn args = Exp.apply fn (List.map (fun x -> Nolabel,x) args)
  let nth e i = call (Exp.ident (Location.mknoloc (Longident.Ldot(Longident.Lident "List","nth"))))
                     [e;Exp.constant (Const.int i)]
  let helper s = Exp.ident (Location.mknoloc (Longident.Ldot(Longident.Lident "Miz3_input_values",s)))

  (* An old source file may choose a different numeral or infix overload
     from the session which will read the generated proof. Preserve the
     original spelling when it still denotes the same term there. *)
  let syntax = Miz3_parse_scope.snapshot
  let reader_syntax = ref (syntax ())
  let changed_fixity = ref false
  let different_fixity (_,_,_,bind1,pre1,inf1,_) (_,_,_,bind2,pre2,inf2,_) =
    bind1<>bind2 || pre1<>pre2 || inf1<>inf2
  let with_syntax = Miz3_parse_scope.with_syntax

  let printed_quote s =
    if Miz3_parse_scope.same !reader_syntax (syntax ()) then s
    else try
      let source = syntax () in
      let original = parse_term s in
      with_syntax !reader_syntax (fun () ->
        let matches q =
          let parse () = try aconv original (parse_term q)
                         with Failure _ | Noparse -> false in
          parse () && (q=s || with_syntax source parse) in
        if matches s then s else
        let rev0 = !reverse_interface_mapping and types = !print_types_of_subterms in
        reverse_interface_mapping := false; print_types_of_subterms := 2;
        Fun.protect ~finally:(fun () -> reverse_interface_mapping := rev0;
          print_types_of_subterms := types) (fun () ->
          let t = miz3_printable_term original in
          let q = string_of_term t in
          if matches q then q else
          let q = Format.asprintf "%a" miz3_explicit_term t in
          if matches q then q else s))
    with Failure _ | Noparse -> s

  let rec list_items e = match e.pexp_desc with
    | Pexp_construct({Location.txt=Longident.Lident "[]";_},None) -> Some []
    | Pexp_construct({Location.txt=Longident.Lident "::";_},Some {pexp_desc=Pexp_tuple [h;t];_}) ->
        Option.map (fun rest -> h::rest) (list_items t)
    | _ -> None
  let text e =
    (* HOL adds alphabetic infixes to OCaml. Pprintast prints their names in
       prefix applications without parentheses, which HOL rejects on read-back.
       Adjust only identifier expressions in this printing copy of the AST. *)
    let base = Ast_mapper.default_mapper in
    let expr self e = match e.pexp_desc with
      | Pexp_apply(({pexp_desc=Pexp_ident {Location.txt=Longident.Lident "parse_term";_};_} as f),
                   [Nolabel,({pexp_desc=Pexp_constant(Pconst_string(s,_,_));_} as arg)]) ->
          let q = printed_quote s in
          if q=s then e else
          {e with pexp_desc=Pexp_apply(f,[Nolabel,{arg with pexp_desc=Pexp_constant(Const.string q)}])}
      (* In Miz3, :: starts a line comment. Keep ordinary list literals.
         For an open tail, print the same two OCaml list constructor arguments
         through the standard library function, without changing their scope. *)
      | Pexp_construct({Location.txt=Longident.Lident "::";_},
             Some {pexp_desc=Pexp_tuple [head;tail];_}) when list_items tail=None ->
          let cons=Exp.ident(Location.mknoloc(Longident.Ldot(Longident.Ldot(
            Longident.Lident "Stdlib","List"),"cons"))) in
          Exp.apply cons [Nolabel,self.Ast_mapper.expr self head;Nolabel,self.Ast_mapper.expr self tail]
      | Pexp_ident ({Location.txt=Longident.Lident ("o" | "upto" as op);_} as loc) ->
          {e with pexp_desc=Pexp_ident {loc with Location.txt=Longident.Lident ("(" ^ op ^ ")")}}
      | _ -> base.expr self e in
    let mapper = {base with expr=expr} in
    Format.asprintf "%a" Pprintast.expression (mapper.expr mapper e)
  let str s = Exp.constant (Const.string s)
  let rec arguments e args = match e.pexp_desc with
    | Pexp_apply(f,xs) when List.for_all (fun (l,_) -> l=Nolabel) xs ->
        arguments f (List.map snd xs @ args)
    | Pexp_ident {Location.txt=Longident.Lident n;_} -> n,args
    | Pexp_ident {Location.txt=Longident.Ldot(Longident.Lident "Sections",
          ("section_proof" | "finalize_theorem" as name));_} -> "Sections." ^ name,args
    | _ -> "",args
  let list es =
    let lid s = Location.mknoloc (Longident.Lident s) in
    List.fold_right (fun e rest -> Exp.construct (lid "::") (Some(Exp.tuple [e;rest]))) es
      (Exp.construct (lid "[]") None)

  (* Compile the original tactic closures in one phrase. Keep local let
     values in scope both for execution and in the rendered Miz3 justification. *)
  let uses bs expr =
    let names = List.filter_map (fun b -> match b.pvb_pat.ppat_desc with
      | Ppat_var n -> Some n.Location.txt | _ -> None) bs in
    if List.length names <> List.length bs then true else
    let used = ref false and base = Ast_iterator.default_iterator in
    let visit self e =
      (match e.pexp_desc with
       | Pexp_ident {Location.txt=Longident.Lident n;_} when List.mem n names -> used := true
       | _ -> ());
      if not !used then base.expr self e in
    let iter = {base with expr=visit} in iter.expr iter expr; !used

  let protected_tactic code =
    let reserved = List.exists (function _,Ident "let",_ -> true
      | _,Resword w,_ -> List.mem w mizar_words | _ -> false) (lex2 code) in
    (* A cons pattern cannot be printed as a function call. Use the native
       OCaml evaluator when the actual Miz3 lexer would consume a comment. *)
    let rec has_comment = function
      | [] -> false
      | (" " | "\t" | "\n" | "\r")::rest -> has_comment rest
      | chars -> let token,rest=rawtoken chars in
          String.starts_with ~prefix:"::" token || has_comment rest in
    let markup=String.contains code ':' && (try has_comment (explode code) with Noparse -> true) in
    if reserved || markup then "exec_tactic " ^ Printf.sprintf "%S" code else code

  let printed_let original recursion bindings body =
    if not(uses bindings body) then body else
    let private_proof b = match b.pvb_pat.ppat_desc with
      | Ppat_var _ -> Miz3_source_expression.direct_proof b.pvb_expr
      | _ -> false in
    (* A nonrecursive and-group has no dependencies between siblings. Keep
       the original group when compiling the source closures. A written
       justification only needs to re-prove the private lemmas it cites. *)
    let kept=match recursion,bindings with
      | Nonrecursive,_::_::_ when List.for_all private_proof bindings ->
          List.filter (fun b -> uses [b] body) bindings
      | _ -> bindings in
    {original with pexp_desc=Pexp_let(recursion,kept,body)}

  (* Keep the intermediate conjunction generated by bounded case expansion
     inside the certificate. A long list of arithmetic instances obscures
     the finite-case claim. Leave the surrounding case split visible. *)
  let bounded_case_certificate expression =
    let rec stages e rest = match arguments e [] with
      | "then_",[left;right] -> stages left (stages right rest)
      | _ -> e::rest in
    match arguments expression [] with
    | "then_",[_;last] when fst(arguments last [])="REPEAT" ->
        let is_expansion e = match arguments e [] with
          | "CONV_TAC",[conversion] -> arguments conversion []=("EXPAND_CASES_CONV",[])
          | _ -> false in
        let straight e = not(List.mem (fst(arguments e [])) ["thenl_";"orelse_"]) in
        let steps=stages expression [] in
        List.exists is_expansion steps && List.for_all straight steps
    | _ -> false

  let rec script wrap e =
    let leaf x =
      let printed = wrap x in
      let code = text printed in
      (* Miz3 reserves "let" even inside parentheses in a by-clause.
         Quote scoped OCaml tactics using Miz3's existing evaluator. *)
      let label = protected_tactic code in
      call (helper "leaf") [str label;x] in
    match e.pexp_desc,arguments e [] with
    | Pexp_let(r,bs,body),_ ->
        let scope x = {e with pexp_desc=Pexp_let(r,bs,x)} in
        scope (script (fun x -> wrap (printed_let e r bs x)) body)
    | _ when bounded_case_certificate e -> leaf e
    | _,("then_",[a;_]) when fst (arguments a [])="META_EXISTS_TAC" ->
        (* Its witness is a HOL metavariable instantiated by the following
           tactic. A separate Miz3 claim would freeze it as a free variable. *)
        leaf e
    | _,("then_",[a;b]) when fst (arguments b [])="IMP_RES_TAC" ->
        (* HOL88 resolution generalizes variables that do not occur in a
           theorem's hypotheses. Rebuild a preceding derived assumption in
           the same tactic so its actual hypotheses reach the resolver. *)
        (match arguments a [] with
         | "ASSUME_TAC",[_] -> leaf e
         | "then_",[prefix;given] when fst (arguments given [])="ASSUME_TAC" ->
             call (ident "@") [script wrap prefix;leaf (call (ident "then_") [given;b])]
         | _ -> call (ident "@") [script wrap a;leaf b])
    | _,("then_",[a;b]) -> call (ident "@") [script wrap a;leaf b]
    | _,("thenl_",[a;b]) -> (match list_items b with
        | Some branches -> call (helper "parallel") [script wrap a;list (List.map (script wrap) branches)]
        | None -> leaf e)
    | _ -> leaf e

  (* Replaying a theorem in an earlier OCaml environment requires only this
     fresh module in addition to the names visible in the original source. *)
  let check_reader = ref (fun (_:unit -> unit) -> ())
  let different_reader_rewrites = ref false
  let with_values ?(reader_rewrites=basic_rewrites ()) ?(reader_congs=basic_congs ()) current f =
    let source = !Toploop.toplevel_env in
    let add env name =
      let path,decl = Env.lookup_module ~use:false ~loc:Location.none
        (Longident.Lident name) current in
      match path with
      | Path.Pident key -> Env.add_module_declaration ~check:false key Types.Mp_present decl env
      | _ -> failwith "unexpected Miz3 value module" in
    (* Share the checker result slots and forward-rule evaluator with an
       earlier source environment. Mathematical names in a written proof
       continue to resolve at the original HOL binding. *)
    let add_slot env name =
      let path,desc=Env.lookup_value ~use:false ~loc:Location.none
        (Longident.Lident name) current in
      match path with Path.Pident key -> Env.add_value key desc env
      | _ -> failwith "unexpected Miz3 evaluator result" in
    let env=List.fold_left add source ["Miz3_input_values";"Miz3_import_facts"] in
    let env=List.fold_left add_slot env ["exec_thm_out";"exec_tactic_out";
      "exec_thmtactic_out";"exec_thmlist_tactic_out";"exec_conv_out";"miz3_forward_rule";"MIZ3_HOL_POST_RULE"] in
    (* A written tactic with a lexical let can use Miz3's quoted evaluator.
       The source often predates loading Miz3. Preserve any evaluator that
       the development itself already supplied. *)
    let env=try
      ignore(Env.lookup_value ~use:false ~loc:Location.none (Longident.Lident "exec_tactic") env);
      env
    with Env.Error _ -> add_slot env "exec_tactic" in
    let previous= !check_reader and old_rules= !different_reader_rewrites in
    let initial=basic_rewrites () in
    different_reader_rewrites := initial!=reader_rewrites && initial<>reader_rewrites;
    check_reader := (fun read ->
      let before= !Toploop.toplevel_env and source_rewrites=basic_rewrites ()
      and source_congs=basic_congs () in
      let change=source_rewrites!=reader_rewrites && source_rewrites<>reader_rewrites in
      let change_congs=source_congs!=reader_congs && source_congs<>reader_congs in
      Toploop.toplevel_env := current;
      Fun.protect ~finally:(fun () ->
        Toploop.toplevel_env := before;
        if change then set_basic_rewrites source_rewrites;
        if change_congs then set_basic_congs source_congs) (fun () ->
          if change then set_basic_rewrites reader_rewrites;
          if change_congs then set_basic_congs reader_congs;
          with_syntax !reader_syntax read));
    Toploop.toplevel_env := env;
    Fun.protect ~finally:(fun () -> Toploop.toplevel_env := source;
      check_reader := previous; different_reader_rewrites := old_rules) f

  let execute_into slot expression =
    slot := None;
    Miz3_input_values.exception_text := None;
    let buf = Buffer.create 200 in
    let fmt = Format.formatter_of_buffer buf in
    let expression = call (helper "protect")
      [Exp.fun_ Nolabel None (Pat.any ()) expression] in
    let ok = Toploop.execute_phrase false fmt (Ptop_def [Str.eval expression]) in
    Format.pp_print_flush fmt ();
    match ok,!slot with
    | true,Some x -> slot := None; x
    | _ -> failwith ("Miz3 HOL input compilation: " ^
        Option.value !Miz3_input_values.exception_text ~default:(Buffer.contents buf))

  let execute expression = execute_into Miz3_input_values.result expression

  let tree goal steps =
    let t = prooftree_of_script ([],goal) steps in
    if not (miz3_closed_prooftree t) then failwith "Miz3 replay left an open HOL goal";
    t
  let source_goal expected tm =
    match expected with
    | Some original when not (aconv tm original) ->
        (* HOL invents fresh type variable names for unconstrained types.
           Use the source names only after checking a bijective renaming. *)
        let _,_,tys = term_match [] tm original in
        if List.for_all (fun (t,_) -> is_vartype t) tys &&
           List.length (type_vars_in_term tm) = List.length (type_vars_in_term original) &&
           aconv (inst tys tm) original then original else failwith "source quotation changed"
    | _ -> tm

  let proof_steps ?expected ?(scope=Fun.id) ?(printed=Fun.id) goal tac =
    let tm,steps = execute (scope (call (helper "store") [goal;script printed tac])) in
    source_goal expected tm,steps

  let proof ?expected ?scope ?printed goal tac =
    let tm,steps=proof_steps ?expected ?scope ?printed goal tac in
    tm,tree tm steps

  let finish t =
    (* Stable HOL names preserve the type of overloaded literals after more
       developments have changed the default overload (e.g. INT_ABS_0). *)
    let previous = !reverse_interface_mapping and types = !print_types_of_subterms in
    let second = !miz3_second_parse in
    reverse_interface_mapping := false;
    print_types_of_subterms := 2;
    if !changed_fixity then
      miz3_second_parse := Some(fun f -> with_syntax !reader_syntax f);
    Fun.protect ~finally:(fun () -> reverse_interface_mapping := previous;
        print_types_of_subterms := types; miz3_second_parse := second)
      (fun () -> step_of_prooftree "" 1 [] t)
  let on_structured_fallback = ref (fun (_:string) -> ())
  let on_compact_trace = ref (fun (_:step) -> ())
  let prefer_original_tactic = ref false
  (* Retain the source theorem's name when the claim itself determines
     the specialization. Parse the source expression without executing it. *)
  let source_ast source =
    match !Toploop.parse_toplevel_phrase (Lexing.from_string (source ^ ";;")) with
    | Ptop_def [{pstr_desc=Pstr_eval(expr,_);_}]
    | Ptop_def [{pstr_desc=Pstr_value(_,[{pvb_pat={ppat_desc=Ppat_var {txt="it";_};_};
                                           pvb_expr=expr;_}]);_}] -> expr
    | _ -> failwith "expected a single OCaml expression"

  let source_application source =
    try arguments (source_ast source) []
    with Syntaxerr.Error _ | Stream.Error _ | Failure _ -> "",[]

  (* A local arithmetic theorem is often used immediately as the premise
     of a fact-adding tactic. Its source rule gives the standalone prover
     for that fact. The renderer tests it on the actual recorded HOL claim. *)
  let literal_premise source =
    try
      let expr=source_ast source in
      let expr=match arguments expr [] with
        | "exec_tactic",[{pexp_desc=Pexp_constant(Pconst_string(code,_,_));_}] -> source_ast code
        | _ -> expr in
      match expr.pexp_desc with
      | Pexp_let(Nonrecursive,[b],body) when Miz3_source_expression.literal_fact b.pvb_expr ->
          (match b.pvb_pat.ppat_desc,arguments body [] with
           | Ppat_var name,(_,[target;rules]) when fst(arguments target [])="parse_term" ->
               (match list_items rules with
                | Some [{pexp_desc=Pexp_ident {Location.txt=Longident.Lident v;_};_}]
                    when v=name.Location.txt ->
                    (match fst(arguments b.pvb_expr []) with
                     | "REAL_ARITH" -> Some("REAL_ARITH_TAC",REAL_ARITH_TAC)
                     | "INT_ARITH" -> Some("INT_ARITH_TAC",INT_ARITH_TAC)
                     | "ARITH_RULE" -> Some("ARITH_TAC",ARITH_TAC)
                     | _ -> None)
                | _ -> None)
           | _ -> None)
      | _ -> None
    with Syntaxerr.Error _ | Stream.Error _ | Failure _ -> None

  (* Restore HOL's quotation syntax only at actual term-parser applications.
     Reparse the whole OCaml expression to check scope, strings and delimiters. *)
  let quoted_tactic source =
    if not(String.contains source '"') then source else
    try
      let original=source_ast source and edits=ref [] in
      let base=Ast_iterator.default_iterator in
      let visit self e=match arguments e [] with
        | "parse_term",[{pexp_desc=Pexp_constant(Pconst_string(term,_,_));_}]
            when not(String.contains term '`') ->
            let loc=e.pexp_loc in
            edits:=(loc.loc_start.pos_cnum,loc.loc_end.pos_cnum,"`" ^ term ^ "`")::!edits
        | _ -> base.expr self e in
      let scan={base with expr=visit} in scan.expr scan original;
      if !edits=[] then source else
      let replace acc (first,last,quote)=
        String.sub acc 0 first ^ quote ^ String.sub acc last (String.length acc-last) in
      let candidate=List.fold_left replace source (List.sort (fun a b -> compare b a) !edits) in
      let surface e=Format.asprintf "%a" Pprintast.expression e in
      if surface original=surface(source_ast candidate) then candidate else source
    with Syntaxerr.Error _ | Stream.Error _ | Failure _ | Invalid_argument _ -> source

  let rec instance_name expr = match arguments expr [] with
    | ("SPECL"|"SPEC"|"ISPECL"|"ISPEC"|"INST"|"INST_TYPE"),[_;th]
    | "SPEC_ALL",[th] -> instance_name th
    | name,[] when name<>"" -> Some name
    | _ -> None

  (* A user-defined fact-adding tactic may cite a theorem for its stated
     claim. Let the goal tree establish what the tactic actually added. *)
  let cited_fact_rule source fact = match source_application source with
    | _,[quotation;rules] ->
        (match arguments quotation [],list_items rules with
         | ("parse_term",[{pexp_desc=Pexp_constant(Pconst_string(q,_,_));_}]),
           Some [({pexp_desc=Pexp_ident _;_} as rule)] ->
             (try if aconv (parse_term q) fact then Some(text rule) else None
              with Failure _ | Noparse -> None)
         | _ -> None)
    | _ -> None

  let named_instance source = match source_application source with
    | "ASSUME_TAC",[th] -> instance_name th
    | _ -> None

  (* Recover the inference which was applied to a local assumption before
     it was moved into the goal. The renderer checks the exact HOL result. *)
  let assumption_rule source = match source_application source with
    | ("POP_ASSUM"|"FIRST_ASSUM"|"FIRST_X_ASSUM"),[use] ->
        (match arguments use [] with
         | "o",[move;rule] when arguments move []=("MP_TAC",[]) ->
             (match arguments rule [] with
              | ("SPEC"|"ISPEC"|"SPECL"|"ISPECL"|"AP_TERM"|"AP_THM"|"MATCH_MP"|
                 "REWRITE_RULE"|"ONCE_REWRITE_RULE"|"SIMP_RULE"),[_] -> Some(text rule)
              | _ -> None)
         | _ -> None)
    | _ -> None

  let rewrite_names source =
    match source_application source with
    | name,[rules] when List.mem name ["REWRITE_TAC";"ONCE_REWRITE_TAC";"PURE_REWRITE_TAC";
         "PURE_ONCE_REWRITE_TAC";"ASM_REWRITE_TAC";"SIMP_TAC";"ASM_SIMP_TAC"] ->
        (match list_items rules with None -> None | Some rules ->
          let changed=ref false in
          let simplify expr=match arguments expr [],instance_name expr with
            | (_,(_::_)),Some th -> changed:=true;th
            | _ -> text expr in
          let names=List.map simplify rules in
          if !changed then Some(name ^ " [" ^ String.concat "; " names ^ "]") else None)
    | _ -> None

  let combined_rewrite first second =
    match source_application first,source_application second with
    | (f,[xs]),(g,[ys]) when f=g && List.mem f ["REWRITE_TAC";"PURE_REWRITE_TAC";
          "ASM_REWRITE_TAC";"SIMP_TAC";"ASM_SIMP_TAC"] ->
        (match list_items xs,list_items ys with
         | Some a,Some b ->
             let add seen item=let s=text item in if List.mem s seen then seen else s::seen in
             let rules=List.rev(List.fold_left add [] (a@b)) in
             Some(f ^ " [" ^ String.concat "; " rules ^ "]")
         | _ -> None)
    | _ -> None

  (* A later development can extend HOL's default rewrite net. If that
     changes an intermediate goal, try the original explicitly named rules
     alone. Keep the spelling only when it reproduces every labelled goal
     in both environments. *)
  let portable_rewrites tree =
    let rec walk = function
      | Open_goal _ as t -> t
      | Prooftree(g,(source,tac),children) ->
          let revised = if children=[] || not(Miz3_readable.tactic_named "REWRITE_TAC" source)
            then None else match source_application source with
            | "REWRITE_TAC",[rules] -> (match list_items rules with
                | Some items when List.for_all (fun e -> match e.pexp_desc with
                    | Pexp_ident _ -> true | _ -> false) items ->
                    let expected=List.map goal_of_prooftree children in
                    let matches tactic =
                      try let _,goals,_=TIMED_TAC 1 tactic g in
                          List.length goals=List.length expected &&
                          List.for_all2 (fun (asl,w) (other,v) -> asl=other && aconv w v) goals expected
                      with Failure _ | Timeout | Noparse -> false in
                    let pure="PURE_REWRITE_TAC " ^ text rules in
                    let works=ref false in
                    (try !check_reader (fun () ->
                       if not(matches (exec_tactic source)) then works:=matches (exec_tactic pure));
                       if !works then let tactic=exec_tactic pure in
                         if matches tactic then Some(pure,tactic) else None
                       else None
                     with Failure _ | Timeout | Noparse -> None)
                | _ -> None)
            | _ -> None in
          Prooftree(g,Option.value revised ~default:(source,tac),List.map walk children) in
    if !different_reader_rewrites then walk tree else tree

  let tactic_sketch ?(fallback="tactic") ?replay tree =
    let tree=portable_rewrites tree in
    let checked render =
      let attempt ()=Miz3_readable.checked !check_reader render tree in
      match attempt () with
      | Result.Error reason when String.starts_with ~prefix:"reader read-back:" reason &&
          not(Miz3_parse_scope.same (syntax ()) !reader_syntax) ->
          (* Keep source notation when possible. A later overload can make a
             previously readable header or intermediate fact mean something
             else. Ask the printer to choose a spelling in both grammars. *)
          let previous= !miz3_second_parse and spelling= !miz3_reader_spelling in
          Fun.protect ~finally:(fun () ->
            miz3_second_parse:=previous; miz3_reader_spelling:=spelling) (fun () ->
            miz3_second_parse:=Some(fun parse -> with_syntax !reader_syntax parse);
            miz3_reader_spelling:=Some(fun render -> with_syntax !reader_syntax render);
            attempt ())
      | result -> result in
    match checked Miz3_readable_list.generate with
    | Ok step -> Sketch("readable-list-induction",step)
    | Result.Error _ ->
        (* Some native justifications can use the original conjunction
           whole. Others depend on HOL having split it into assumptions.
           Check the shorter form first, then retain explicit projections
           when the original tactic needs them. *)
        let attempt forward_facts =
          let with_quotes format_tactic =
            let with_sets implicit_sets =
              let with_groups closed_groups =
                let shared=ref false in
                let render=Miz3_readable.render ~closed_groups ~implicit_sets ~forward_facts ~named_instance
                  ~assumption_rule ~rewrite_names ~combined_rewrite ~format_tactic ~literal_premise ~cited_fact_rule in
                match checked (render (Some shared)) with
                | Result.Error _ when !shared -> checked (render None)
                | result -> result in
              let moved=ref false in
              match with_groups (Some moved) with
              | Result.Error _ when !moved -> with_groups None
              | result -> result in
            let used=ref false in
            match with_sets (Some used) with
            | Result.Error _ when !used -> with_sets None
            | result -> result in
          let changed=ref false and cache=Hashtbl.create 16 in
          let quote s=match Hashtbl.find_opt cache s with
            | Some result -> result
            | None -> let result=quoted_tactic s in
                if s<>result then changed:=true;
                Hashtbl.add cache s result; result in
          match with_quotes quote with
          | Result.Error _ when !changed -> with_quotes Fun.id
          | result -> result in
        let lifted=ref false in
        let result=match attempt (Some lifted) with
          | Result.Error _ when !lifted -> attempt None
          | result -> result in
        match result with
        | Ok step -> Sketch(Miz3_readable.presentation tree,step)
        | Result.Error reason ->
            !on_structured_fallback reason;
            let traced = match replay with Some run -> portable_rewrites (run ()) | None -> tree in
            Sketch(fallback,finish traced)

  let compact_proof ~preferred tm tactic =
    try
      let code=protected_tactic (quoted_tactic (text tactic)) in
      if not preferred && String.length code > 4096 then None else
      let proof=Prooftree(([],tm),(code,exec_tactic code),[]) in
      (* An explicit retry spends more of the batch budget on the original
         tactic. Leave room for read-back in both scopes and the batch check. *)
      let step_seconds=if preferred then max 4 (!timeout / 4) else 4 in
      match Miz3_readable.checked ~step_seconds !check_reader Miz3_readable.generate proof with
      | Ok step -> Some step
      | Result.Error _ -> None
    with Failure _ | Noparse | Timeout -> None

  let proved_sketch ~expected ~scope ~printed goal tactic =
    let preferred =
      if !prefer_original_tactic then
        (try
           let tm,_ = execute (scope (call (helper "store") [goal;list []])) in
           compact_proof ~preferred:true (source_goal (Some expected) tm) (printed tactic)
         with Failure _ | Noparse | Timeout -> None)
      else None in
    match preferred with
    | Some step -> Sketch("readable-direct",step)
    | None ->
        let tm,steps=proof_steps ~expected ~scope ~printed goal tactic in
        match steps with
        | [Tac(label,apply)] ->
            (* Check a single source tactic before discovering its steps. *)
            let candidate=Prooftree(([],tm),(label,apply),[]) in
            tactic_sketch ~replay:(fun () -> tree tm steps) candidate
        | _ ->
            let ordinary=tactic_sketch (tree tm steps) in
            match ordinary with
            | Sketch("tactic",step) when not !prefer_original_tactic ->
                let size=String.length(string_of_miz3_theorem step) in
                (* Keep both renderings available when the original tactic
                   substantially shortens the proof produced from its trace. *)
                (try match compact_proof ~preferred:false tm (printed tactic) with
                 | Some candidate when String.length(string_of_miz3_theorem candidate) <= size/2 ->
                     if size <= 131_072 then !on_compact_trace step;
                     Sketch("readable-direct",candidate)
                 | _ -> ordinary
                 with Failure _ | Noparse | Timeout -> ordinary)
            | _ -> ordinary

  let shared = Hashtbl.create 16

  let mizarlight_theorem file expected quotation steps =
    let start=steps.pexp_loc.Location.loc_start.Lexing.pos_cnum in
    let stop=steps.pexp_loc.Location.loc_end.Lexing.pos_cnum in
    let ic=open_in_bin file in
    let source=Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
      seek_in ic start; really_input_string ic (stop-start)) in
    (* Printing the OCaml AST would turn the development's "at", "by" and
       "using" infixes into prefix applications rejected by its own grammar. *)
    let code="exec_tactic " ^ Printf.sprintf "%S" ("steps (" ^ source ^ ")") in
    let true_goal=Exp.tuple [list [];call (ident "concl") [ident "TRUTH"]] in
    let goal=call (ident "parse_mterm") [quotation;true_goal] in
    let tactic=call (ident "steps") [steps] in
    let tm,script=execute (call (helper "store")
      [goal;call (helper "leaf") [str code;tactic]]) in
    ignore(miz3_invented_inst tm expected);
    Sketch("Mizar Light declarative proof",finish (tree expected script))

  (* Read the development's own declarative theorem parser. Replace only
     its final prove calls, so its original statement grammar, proof/qed
     boundaries, Unicode normalisation and tactic interpreter are retained. *)
  let readable_definition file wanted =
    let file = Filename.concat (Filename.dirname file) "readable.ml" in
    let entries = Hashtbl.fold (fun (_,_,name) b acc ->
      if name=wanted then b.rhs::acc else acc) (bindings file) [] in
    match entries with [one] -> one | _ -> failwith ("ambiguous readable parser " ^ wanted)

  let readable_argument file argument = match arguments argument [] with
    | "parse_qproof",[raw] -> call (readable_definition file "parse_qproof") [raw]
    | _ -> argument

  let readable_theorem file expected argument =
    let definition = readable_definition file "theorem" in
    let argument = readable_argument file argument in
    let replaced = ref [] in
    let expr self e = match arguments e [] with
      | "prove",[{pexp_desc=Pexp_tuple [goal;tactic];_}] ->
          (match arguments tactic [] with
           | ("StringToTactic"|"StepToTactic" as name),[script] ->
               replaced := name :: !replaced;
               call (helper "readable") [goal;str name;ident name;script]
           | _ -> failwith "unrecognised readable proof interpreter")
      | _ -> Ast_mapper.default_mapper.expr self e in
    let mapper={Ast_mapper.default_mapper with expr=expr} in
    let parser=mapper.expr mapper definition in
    if List.sort compare !replaced<>["StepToTactic";"StringToTactic"] then
      failwith "incomplete readable theorem parser";
    let goal,steps=execute (call parser [argument]) in
    ignore(miz3_invented_inst goal expected);
    Sketch("readable proof",finish (tree expected steps))

  (* Both interactive e and prove_by_refinement focus the first pending goal.
     A command can itself contain THEN or THENL; visit its open leaves in HOL
     order before continuing with any older sibling. *)
  let first_goal_tree expected commands =
    let pending = ref commands in
    let rec fill = function
      | Prooftree(g,t,children) -> Prooftree(g,t,List.map fill children)
      | Open_goal g -> match !pending with
          | step::rest -> pending := rest; fill (prooftree_of_script g step)
          | [] -> failwith "refinement script left an open HOL goal" in
    let proof = fill (Open_goal ([],expected)) in
    if !pending<>[] then failwith "extra tactics after the refinement goal closed";
    proof

  let rec scopes e scope printed = match e.pexp_desc with
    | Pexp_let(r,bs,body) ->
        let wrap x = {e with pexp_desc=Pexp_let(r,bs,x)} in
        scopes body (fun x -> scope(wrap x)) (fun x -> printed(printed_let e r bs x))
    | _ -> e,scope,printed

  let refinement_theorem directory expected scope printed goal tactics =
    let tactics,list_scope,printed = scopes tactics Fun.id printed in
    let entries = match list_items tactics with
      | Some entries -> entries | None -> failwith "expected a literal HOL refinement list" in
    let label = ident "LABEL_ALL_TAC" in
    let after = if directory="Jordan" then
      call (helper "refinement_tail") [call (ident "!") [ident "EVERY_STEP_TAC"];label]
      else script Fun.id label in
    let entry e = call (ident "@") [script printed e;
      Exp.ifthenelse (call (ident "!") [ident "labels_flag"]) after (Some(list []))] in
    let tm,steps = execute_into Miz3_input_values.refinements
      (scope (call (helper "store_refinements") [goal;list_scope (list (List.map entry entries))])) in
    ignore(miz3_invented_inst tm expected);
    tactic_sketch (first_goal_tree expected steps)

  (* Sections.section_proof generalizes exactly the listed variables, then
     runs each original tactic on the first open goal. A closed source
     sequent lets us check the reconstructed section goal before replay. *)
  let section_theorem stock section_hyps scope printed names goal tactics =
    let expected=concl stock in
    let count=match list_items names with
      | Some xs -> List.length xs | None -> failwith "expected source section variable names" in
    let entries=match list_items tactics with
      | Some xs -> xs | None -> failwith "expected source section tactics" in
    let target=call (helper "section_statement") [names;goal] in
    let gen=call (ident "REPLICATE_TAC") [Exp.constant(Const.int count);ident "GEN_TAC"] in
    let commands=(if count=0 then [] else [script Fun.id gen]) @ List.map (script printed) entries in
    let tm,steps=execute_into Miz3_input_values.refinements
      (scope (call (helper "store_refinements") [target;list commands])) in
    (* The original section fixes types of free variables in the quotation.
       Accept only type instantiation and alpha conversion of that quotation. *)
    let _,_,types=term_match [] tm expected in
    if not(aconv (inst types tm) expected) then failwith "different HOL section statement";
    let closed=concl(DISCH_ALL stock) in
    let rec introduce count term =
      if count=0 then begin
        if not(aconv term expected) then failwith "different closed section conclusion"; []
      end else
        let premise,body=dest_imp term in
        let label=match List.find_opt (fun (_,h) -> aconv h premise) section_hyps with
          | Some(name,_) -> name | None -> failwith "missing original section hypothesis" in
        [Tac(Printf.sprintf "DISCH_THEN (LABEL_TAC %S)" label,DISCH_THEN (LABEL_TAC label))]::
        introduce (count-1) body in
    let context=introduce (List.length(hyp stock)) closed in
    match tactic_sketch (first_goal_tree closed (context @ steps)) with
    | Sketch(_,step) when hyp stock<>[] -> Sketch("UNDISCH",step)
    | sketch -> sketch

  let interactive_theorem file expected expression =
    let dummy = call (ident "concl") [ident "TRUTH"] in
    let compile command =
      let capture name arg = match name,arguments arg [] with
        | "g",_ -> call (helper "store") [arg;list []]
        | "e",("StringToTactic",[s]) ->
            call (helper "readable") [dummy;str "StringToTactic";ident "StringToTactic";s]
        | "e",_ -> call (helper "store") [dummy;script Fun.id arg]
        | _ -> failwith "unsupported interactive command" in
      match arguments command [] with
      | ("g"|"e" as name),[arg] -> execute (capture name arg)
      | ("interactive_goal"|"interactive_proof" as wrapper),[arg]
        when Filename.basename(Filename.dirname file)="RichterHilbertAxiomGeometry" ->
          let action = if wrapper="interactive_goal" then "g" else "e" in
          let count = ref 0 in
          let expr self e = match arguments e [] with
            | name,[a] when name=action -> incr count; capture name a
            | _ -> Ast_mapper.default_mapper.expr self e in
          let mapper = {Ast_mapper.default_mapper with expr=expr} in
          let fn = mapper.expr mapper (readable_definition file wrapper) in
          if !count<>1 then failwith ("unrecognised interactive action in " ^ wrapper);
          execute (call fn [readable_argument file arg])
      | _ -> failwith "unsupported interactive proof syntax" in
    match expression.pexp_desc with
    | Pexp_tuple (start::steps) ->
        let tm,_ = compile start in
        ignore(miz3_invented_inst tm expected);
        let commands = List.map (fun e -> snd(compile e)) steps in
        tactic_sketch ~fallback:"interactive proof" (first_goal_tree expected commands)
    | _ -> failwith "missing interactive HOL transcript"

  let proved_conjunction e = match arguments e [] with
    | "o",[select;prove;{pexp_desc=Pexp_tuple [goal;tactic];_}]
      when arguments select []=("CONJUNCTS",[]) && arguments prove []=("prove",[]) ->
        Some(goal,tactic)
    | _ -> None

  (* For a literal tuple of named proofs, use the code for the selected
     component, retaining local bindings it references in the original order. *)
  let tuple_component b rhs =
    let rec select e = match e.pexp_desc with
      | Pexp_tuple xs when List.length xs=List.length b.names -> Some(List.nth xs b.index)
      | Pexp_let(r,bs,body) -> Option.map (fun x ->
          let selected = match r,x.pexp_desc with
            | Nonrecursive,Pexp_ident {Location.txt=Longident.Lident name;_} ->
                List.find_map (fun v -> match v.pvb_pat.ppat_desc with
                  | Ppat_var n when n.Location.txt=name -> Some v.pvb_expr
                  | _ -> (match list_vars v.pvb_pat with None -> None | Some ns ->
                      List.mapi (fun i n -> n.Location.txt,i) ns |> List.assoc_opt name |>
                      Option.map (nth v.pvb_expr))) bs
            | Nonrecursive,Pexp_apply(fn,[Nolabel,{pexp_desc=Pexp_constant(Pconst_integer(index,None));_};
                                              Nolabel,{pexp_desc=Pexp_ident {Location.txt=Longident.Lident name;_};_}])
              when arguments fn []=("el",[]) && not(uses bs fn) ->
                Option.bind (int_of_string_opt index) (fun i ->
                  List.find_map (fun v -> match v.pvb_pat.ppat_desc with
                    | Ppat_var n when n.txt=name && i>=0 && Option.is_some(proved_conjunction v.pvb_expr) ->
                        Some(nth v.pvb_expr i)
                    | _ -> None) bs)
            | _ -> None in
          match selected with Some v -> v
          | None when uses bs x -> {e with pexp_desc=Pexp_let(r,bs,x)}
          | None -> x) (select body)
      | _ -> None in
    if b.layout=Tuple then Option.value (select rhs) ~default:rhs else rhs

  (* A shared tuple tactic often leaves "let t = ... in prove (goal,t)"
     after component selection. Expose the author's tactic to the existing
     declarative printer. The original quotation must be independent of t. *)
  let rec expose_local_tactic expression = match expression.pexp_desc with
    | Pexp_let(recursion,bindings,body) ->
        let body=expose_local_tactic body in
        let retain ()={expression with pexp_desc=Pexp_let(recursion,bindings,body)} in
        (match recursion,bindings,body.pexp_desc with
         | Nonrecursive,[{pvb_pat={ppat_desc=Ppat_var name;_};pvb_expr=tactic;_}],
           Pexp_apply(({pexp_desc=Pexp_ident {txt=Longident.Lident "prove";_};_} as fn),
                     [Nolabel,({pexp_desc=Pexp_tuple [goal;{pexp_desc=Pexp_ident use;_}];_} as pair)])
             when use.txt=Longident.Lident name.txt && not (uses bindings goal) ->
               let arg={pair with pexp_desc=Pexp_tuple [goal;tactic]} in
               {body with pexp_desc=Pexp_apply(fn,[Nolabel,arg])}
         | _ -> retain ())
    | _ -> expression

  (* A theorem-producing HOL rule applied to the stated goal can be the
     entire Miz3 justification. A transformation of an earlier theorem
     should name that theorem. The native reader checks either spelling. *)
  let direct_rule value goal proof =
    let plain = match arguments value [] with
      | "time",fn::args when args<>[] -> call fn args
      | _ -> value in
    let rec simple e = match e.pexp_desc with
      | Pexp_ident _ -> true
      | Pexp_apply(f,args) -> simple f && List.for_all (fun (l,x) ->
          l=Nolabel && simple x) args
      | Pexp_constant(Pconst_string _) -> true
      | Pexp_construct _ -> Option.fold ~none:false ~some:(List.for_all simple) (list_items e)
      | _ -> false in
    if not(simple plain) then None else
    (* The original quotation can be stored in an OCaml term variable.
       Verify its compiler type and full HOL value in the binding's scope.
       A direct citation then runs the original rule on the written goal. *)
    let is_named_goal e = match e.pexp_desc with
      | Pexp_ident id ->
          (try
             let env= !Toploop.toplevel_env in
             let path,desc=Env.lookup_value ~use:false ~loc:id.loc id.txt env in
             let ty=Typ.constr (Location.mknoloc (Longident.Lident "term")) [] in
             let expected=(Typetexp.transl_simple_type env true ty).Typedtree.ctyp_type in
             Ctype.is_equal env false [desc.Types.val_type] [expected] &&
             aconv (Obj.obj (Toploop.eval_value_path env path) : term) goal
           with Env.Error _ | Not_found -> false)
      | _ -> false in
    let last_quote e = match arguments e [] with
      | "parse_term",[{pexp_desc=Pexp_constant(Pconst_string(s,_,_));_}] ->
          (try ignore(miz3_invented_inst (parse_term s) goal);true with Failure _ -> false)
      | _ -> false in
    (* The original rule has already proved this very quotation. Give its
       direct citation the ordinary proof budget. A short speculative deadline
       can discard a correct algebraic certificate under CPU contention. *)
    let expression,step_seconds=match plain.pexp_desc with
      | Pexp_apply(({pexp_desc=Pexp_ident _;_} as f),[Nolabel,arg])
          when is_named_goal arg &&
               (try ignore (exec_conv (text f) : conv);true with Noparse -> false) ->
          f,!timeout
      | Pexp_apply(f,args) when args<>[] && last_quote(snd(List.hd(List.rev args))) ->
          let rule=match List.rev args with _::[] -> f
            | _::rest -> {plain with pexp_desc=Pexp_apply(f,List.rev rest)}
            | [] -> plain in
          rule,!timeout
      | _ -> plain,4 in
    let label=quoted_tactic(text expression) in
    match proof with
    | Prooftree(g,(_,tac),[]) ->
        let proposed=Prooftree(g,(label,tac),[]) in
        (match Miz3_readable.checked ~step_seconds !check_reader (Miz3_readable.render None) proposed with
         | Ok step -> Some(Sketch("readable-direct",step))
         | Result.Error _ -> None)
    | _ -> None

  (* A development can build a theorem transformer of its own, for example
     by partially applying lift_theorem. Accept a named transformer and a
     named premise with the exact kernel types in the original OCaml scope.
     The resulting Miz3 justification names both and must re-prove the goal. *)
  let theorem_transformer names expr = match expr.pexp_desc with
    | Pexp_apply({pexp_desc=Pexp_ident fn;_},
                 [Nolabel,{pexp_desc=Pexp_ident premise;_}])
        when not (List.mem (Longident.last premise.txt) names) ->
        let env = !Toploop.toplevel_env in
        let theorem = Typ.constr (Location.mknoloc (Longident.Lident "thm")) [] in
        let matches id ty =
          let _,value = Env.lookup_value ~use:false ~loc:id.Location.loc id.Location.txt env in
          let expected = (Typetexp.transl_simple_type env true ty).Typedtree.ctyp_type in
          Ctype.is_equal env false [value.Types.val_type] [expected] in
        (try matches fn (Typ.arrow Nolabel theorem theorem) && matches premise theorem
         with Env.Error _ | Not_found -> false)
    | _ -> false

  let registered_premise premise = match premise.pexp_desc with
    | Pexp_apply({pexp_desc=Pexp_ident {txt=Longident.Ldot(Longident.Lident "Miz3_import_facts",
                 ("get" | "definition" | "basic_definition"));_};_},
                 [Nolabel,{pexp_desc=Pexp_constant(Pconst_string _);_}]) -> true
    | _ -> false

  (* A named theorem generator applied to a literal integer has a fixed
     result at this source position. Check its original OCaml signature
     before using that application as the written proof's justification. *)
  let literal_integer_rule expr = match expr.pexp_desc with
    | Pexp_apply(({pexp_desc=Pexp_ident _;_} as fn),
        [Nolabel,{pexp_desc=Pexp_constant(Pconst_integer(_,None));_}]) ->
        let env= !Toploop.toplevel_env in
        let type_named name = Typ.constr (Location.mknoloc (Longident.Lident name)) [] in
        let signature=Typ.arrow Nolabel (type_named "int") (type_named "thm") in
        (try
           let actual=(Typecore.type_expression env fn).Typedtree.exp_type in
           let expected=(Typetexp.transl_simple_type env true signature).Typedtree.ctyp_type in
           Ctype.is_equal env false [actual] [expected]
         with Env.Error _ | Typecore.Error _ | Not_found -> false)
    | _ -> false

  let rec unary_theorem_rule expr = match arguments expr [] with
    | "o",[left;right] -> unary_theorem_rule left && unary_theorem_rule right
    | _,[] when (match expr.pexp_desc with Pexp_ident _ -> true | _ -> false) ->
        let env= !Toploop.toplevel_env in
        (try
           let inferred=(Typecore.type_expression env expr).Typedtree.exp_type in
           let _,model=Env.lookup_value ~use:false ~loc:Location.none (Longident.Lident "GSYM") env in
           Ctype.is_equal env false [inferred] [model.Types.val_type]
         with Env.Error _ | Typecore.Error _ | Not_found -> false)
    | "GEN_REWRITE_RULE",[_;_]
    | ("REWRITE_RULE" | "ONCE_REWRITE_RULE" | "PURE_REWRITE_RULE" | "PURE_ONCE_REWRITE_RULE" |
       "SIMP_RULE" | "MATCH_MP" | "SPEC" | "SPECL" |
       "ISPEC" | "ISPECL" | "DISCH" | "CONV_RULE" | "GEN" | "GENL"),[_] ->
        (* A partial rule in a composition must already have type thm -> thm.
           Check the historical OCaml environment without evaluating the rule. *)
        (try
           let env= !Toploop.toplevel_env in
           let inferred=(Typecore.type_expression env expr).Typedtree.exp_type in
           let _,expected=Env.lookup_value ~use:false ~loc:Location.none
             (Longident.Lident "GSYM") env in
           Ctype.is_equal env false [inferred] [expected.Types.val_type]
         with Env.Error _ | Typecore.Error _ | Not_found -> false)
    | _ -> false

  (* Split the normalizing theorem rules from the original author's prove call.
     Each rule must already typecheck as thm -> thm in the historical scope. *)
  let rec rules_before_prove expr = match arguments expr [] with
    | "prove",[] -> Some []
    | "o",[rule;tail] when unary_theorem_rule rule ->
        Option.map (fun rules -> rule::rules) (rules_before_prove tail)
    | _ -> None

  let normalized_conjunction expr =
    let rec components value rest = match arguments value [] with
      | "o",[left;right] -> components left (components right rest)
      | _ -> value::rest in
    match arguments expr [] with
    | "o",[left;right;pair] ->
        (match components left (components right []) with
         | [select;normalize;prove] when arguments select []=("CONJUNCTS",[]) &&
                                         arguments prove []=("prove",[]) ->
             (match arguments normalize [] with
              | "REWRITE_RULE",[lemmas] ->
                  (match list_items lemmas with
                   | Some [lemma] when arguments lemma []=("FORALL_AND_THM",[]) -> Some pair
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

  let rec expose_conjunction_pair expression = match expression.pexp_desc with
    | Pexp_let (recursion,bindings,body) ->
        (match recursion,bindings,arguments body [] with
         | Nonrecursive,[{pvb_pat={ppat_desc=Ppat_var name;_};
                           pvb_expr=({pexp_desc=Pexp_tuple [_;_];_} as pair);_}],
           ("o",[left;right;{pexp_desc=Pexp_ident use;_}])
           when use.txt=Longident.Lident name.txt &&
                not(uses bindings left || uses bindings right) &&
                Option.is_some(normalized_conjunction body) ->
             {body with pexp_desc=(call (ident "o") [left;right;pair]).pexp_desc}
         | _ -> {expression with pexp_desc=Pexp_let(recursion,bindings,expose_conjunction_pair body)})
    | _ -> expression

  let import_rhs ?(section_hyps=[]) ~file ~occurrence ~stock b rhs =
    changed_fixity := different_fixity (syntax ()) !reader_syntax;
    if Option.is_some b.transcript then interactive_theorem file (concl stock) rhs else
    let declarations = ["define";"new_definition";"new_basic_definition";"new_recursive_definition";
       "new_specification";"new_type_definition";"new_basic_type_definition";"new_inductive_definition";
       "define_type";"define_type_raw";"define_record_type";"define_auto_record_type";
       "new_axiom";"lift_function";"define_quotient_type"] in
    let readable_file = Filename.basename (Filename.dirname file)="RichterHilbertAxiomGeometry" in
    let declarations = if readable_file then
      "NewAxiom"::"NewDefinition"::declarations
      else if Filename.basename(Filename.dirname file)="Unity" then
        "new_infix_definition"::"new_binder_definition"::declarations
      else declarations in
    let declares = ref None in
    let visit self e =
      (match e.pexp_desc with
       | Pexp_ident {Location.txt=Longident.Lident n;_} when List.mem n declarations -> declares := Some n
       | _ -> ()); Ast_iterator.default_iterator.expr self e in
    let scan = {Ast_iterator.default_iterator with expr=visit} in
    let rec result_body e = match e.pexp_desc with Pexp_let(_,_,body) -> result_body body | _ -> e in
    let rule kind value =
      let kind,value,goal = if hyp stock = [] then kind,value,concl stock else
        "UNDISCH",call (ident "DISCH_ALL") [value],concl (DISCH_ALL stock) in
      let checker = if exists miz3_invented_type (type_vars_in_term goal)
                    then "MIZ3_HOL_RULE" else "ACCEPT_TAC" in
      let code = checker ^ " (" ^ text value ^ ")" in
      let label = if value == rhs && value == result_body rhs then protected_tactic code
                  else "exec_tactic " ^ Printf.sprintf "%S" code in
      (* The original binding already supplied the sequent. Try the printed
         rule on that goal before evaluating its OCaml expression again. A
         direct citation must still pass the historical and reader checks. *)
      let candidate = Prooftree(([],goal),(label,(fun g -> exec_tactic code g)),[]) in
      match direct_rule value goal candidate with
      | Some(Sketch(_,step)) when kind="UNDISCH" -> Sketch(kind,step)
      | Some compact -> compact
      | None ->
          let tm,steps = execute (call (helper "rule") [str label;value]) in
          ignore(miz3_invented_inst tm goal);
          Sketch(kind,finish (tree goal steps)) in
    scan.expr scan rhs;
    (* new_inductive_set wraps an inductive relation definition in membership
       notation. Check the rules, induction principle or cases against the
       matching raw result in HOL's registry. A surrounding derived proof
       remains a separate obligation. *)
    (match arguments rhs [] with
     | ("euclid_def"|"jordan_def"|"local_def" as name),[quotation]
         when b.layout=Single && Filename.basename(Filename.dirname file)="Jordan" ->
         (* Jordan/lib_ext.ml calls new_definition on a package-prefixed
            constant. Only accept the original theorem object stored by HOL,
            with the correct qualified constant on the left of its equation. *)
         let package=match name with "euclid_def" -> "euclid"
           | "jordan_def" -> "jordan" | _ -> "trig" in
         (match arguments quotation [] with
          | "parse_term",[{pexp_desc=Pexp_constant(Pconst_string(text,_,_));_}] ->
              (try
                (* ML may call the theorem open_DEF while the quoted HOL
                   constant is open_. Read the head before overload resolution. *)
                let rec head = function
                  | Typing(t,_) | Combp(t,_) -> head t
                  | Varp(n,_) | Constp(n,_) -> n
                  | _ -> failwith "expected a local definition head" in
                let rec lhs = function
                  | Combp(Varp("!",_),Absp(_,body)) -> lhs body
                  | Combp(Combp(Varp(("="|"<=>"),_),left),_) -> head left
                  | _ -> failwith "expected a local defining equation" in
                let parsed,rest=parse_preterm (lex (explode text)) in
                let l,_=dest_eq (snd(strip_forall(concl stock))) in
                let defined,_=dest_const(fst(strip_comb l)) in
                if rest=[] && defined=package ^ "'" ^ lhs parsed &&
                   List.exists (fun th -> th==stock) !the_definitions then
                  declares:=Some "local_definition/new_definition"
               with Failure _ | Noparse -> ())
          | _ -> ())
     | "new_nested_recursive_definition",[_;_] when b.layout=Single &&
           Filename.basename(Filename.dirname file)="Logic" ->
         (* Logic/fol.ml returns a specialization of the new specification
            after fixing the outer parameters of the recursive equations. *)
         let name=List.hd b.names in
         let registered ((names,_),equations)=names=[name] && hyp stock=[] &&
           (try let _,goals,_=MATCH_ACCEPT_TAC equations ([],concl stock) in goals=[]
            with Failure _ -> false) in
         if List.exists registered !the_specifications then
           declares:=Some "new_nested_recursive_definition/new_specification"
     | "new_inductive_set",[_] when b.layout=Tuple && List.length b.names=3 ->
         let normalize th=concl(PURE_REWRITE_RULE [IN] th) in
         let expected=normalize stock in
         let matches (r,i,c)=
           let raw=List.nth [r;i;c] b.index in
           hyp raw=hyp stock && aconv (normalize raw) expected in
         if List.exists matches !the_inductive_definitions then
           declares:=Some "new_inductive_set/new_inductive_definition"
     | _ -> ());
    match !declares with
    | Some head -> Declaration(head,text rhs)
    | None ->
      let projected_rhs = tuple_component b rhs in
      (* A selected literal tuple field is already one theorem expression. *)
      let single_result = b.layout=Single || b.layout=Tuple && projected_rhs != rhs in
      let rhs = expose_local_tactic projected_rhs in
      let rhs = if b.layout=Fixed_list then expose_conjunction_pair rhs else rhs in
      let body,scope,printed = scopes rhs Fun.id Fun.id in
      let normalized=if b.layout=Fixed_list && hyp stock=[] then normalized_conjunction body else None in
      let conjuncts e i = Option.map (fun (g,t) -> i,g,t) (proved_conjunction e) in
      let projected = match body.pexp_desc with
        | Pexp_apply({pexp_desc=Pexp_ident {Location.txt=Longident.Ldot(Longident.Lident "List","nth");_};_},
            [Nolabel,combined;Nolabel,{pexp_desc=Pexp_constant(Pconst_integer(i,None));_}]) ->
            conjuncts combined (int_of_string i)
        | _ when b.layout=Fixed_list -> conjuncts body b.index
        | _ -> None in
      (* splitlist leaves the terminal theorem of an iterated rule intact.
         In particular, its first result may itself be a conjunction. *)
      let split_projection = match arguments body [] with
        | "o",[split;step;{pexp_desc=Pexp_tuple [g;t];_}]
            when b.layout=Split_list && arguments step []=("prove",[]) &&
                 (match arguments split [] with
                  | "splitlist",[pair] -> arguments pair []=("CONJ_PAIR",[])
                  | _ -> false) -> Some(g,t)
        | _ -> None in
      let render_projection fallback g combined subtree project rule =
        let goal=concl (project (ASSUME combined)) in
        let label="SUBGOAL_THEN (" ^ text (printed g) ^ ") " ^ rule in
        let tactic=SUBGOAL_THEN combined (fun th -> ACCEPT_TAC (project th)) in
        let proof=Prooftree(([],goal),(label,tactic),[subtree]) in
        let premise_rule name=if name=label then Some rule else None in
        match Miz3_readable.checked !check_reader (Miz3_readable.render ~premise_rule None) proof with
        | Ok step -> Sketch("readable-structured",step)
        | Result.Error _ -> fallback proof in
      match projected,split_projection with
      | Some(i,g,t),_ ->
          let combined,subtree = proof ~scope ~printed g t in
          let project th = List.nth (CONJUNCTS th) i in
          let rule = "(fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) " ^ string_of_int i ^ "))" in
          render_projection (fun t -> Sketch("projection",finish t)) g combined subtree project rule
      | None,Some(g,t) ->
          let combined,subtree=proof ~scope ~printed g t in
          let project th =
            let front,last=splitlist CONJ_PAIR th in
            if List.length front+1<>List.length b.names then failwith "different splitlist result shape";
            if b.index=List.length front then last else List.nth front b.index in
          let forward=if b.index=List.length b.names-1 then "(snd (splitlist CONJ_PAIR th))"
            else "(List.nth (fst (splitlist CONJ_PAIR th)) " ^ string_of_int b.index ^ ")" in
          let rule="(fun th -> ACCEPT_TAC " ^ forward ^ ")" in
          render_projection (fun t -> tactic_sketch t) g combined subtree project rule
      | None,None -> match arguments body [] with
    | "thm",[argument] -> (match arguments argument [] with
        | "parse_qproof",[{pexp_desc=Pexp_constant(Pconst_string(raw,_,_));_}]
          when String.starts_with ~prefix:";" raw ->
            Native (String.sub raw 1 (String.length raw-1))
        | _ -> failwith "expected a native Miz3 proof quotation")
    | "theorem",[argument] when readable_file -> readable_theorem file (concl stock) (scope argument)
    | "theorem",[quotation;steps] when Filename.basename(Filename.dirname file)="Mizarlight" ->
        mizarlight_theorem file (concl stock) quotation steps
    | "PROVE_HYP",[premise;theorem] ->
        (match rhs.pexp_desc with
         | Pexp_let(Nonrecursive,[binding],_) when hyp stock=[] && not(uses [binding] theorem) ->
             (match binding.pvb_pat.ppat_desc,arguments premise [],arguments binding.pvb_expr [] with
              | Ppat_var v,(name,[]),("prove",[{pexp_desc=Pexp_tuple [claim;tactic];_}])
                  when v.txt=name ->
                  let introduce=call (ident "SUBGOAL_THEN") [claim;ident "ASSUME_TAC"] in
                  let close=call (ident "ACCEPT_TAC") [theorem] in
                  let steps=call (ident "thenl_") [introduce;list [tactic;close]] in
                  proved_sketch ~expected:(concl stock) ~scope:Fun.id ~printed:Fun.id
                    (call (ident "concl") [theorem]) steps
              | _ -> rule "rule" rhs)
         | _ -> rule "rule" rhs)
    | "Sections.finalize_theorem",[{pexp_desc=Pexp_apply(
          {pexp_desc=Pexp_ident {txt=Longident.Ldot(Longident.Lident "Miz3_import_facts","get");_};_},
          [Nolabel,{pexp_desc=Pexp_constant(Pconst_string(id,_,_));_}]);_} as premise] ->
        (* History resolved the original identifier to a distinct earlier
           binding. The ordinary reader must prove that prerequisite first. *)
        let pos=b.pattern.ppat_loc.loc_start in
        (match String.split_on_char ':' id with
         | ["@binding";source;line;column;_;_] when String.ends_with ~suffix:("/" ^ source) file &&
             (int_of_string line,int_of_string column)<(pos.pos_lnum,pos.pos_cnum-pos.pos_bol) -> ()
         | _ -> failwith "expected an earlier section theorem from this source");
        let original=exec_thm (text (scope premise)) in
        let rec introduce goal =
          if aconv goal (concl original) then
            [Tac("ACCEPT_TAC (" ^ text (printed premise) ^ ")",ACCEPT_TAC original)]
          else if is_forall goal then Tac("GEN_TAC",GEN_TAC)::introduce (snd(dest_forall goal))
          else if is_imp goal then Tac("DISCH_TAC",DISCH_TAC)::introduce (snd(dest_imp goal))
          else failwith "different finalization of the original section theorem" in
        let expected=concl(DISCH_ALL stock) in
        (match tactic_sketch (tree expected (introduce expected)) with
         | Sketch(_,step) when hyp stock<>[] -> Sketch("UNDISCH",step)
         | sketch -> sketch)
    | "Sections.section_proof",[names;g;steps] ->
        section_theorem stock section_hyps scope printed names g steps
    | "prove_by_refinement",[{pexp_desc=Pexp_tuple [g;ts];_}]
      when List.mem (Filename.basename(Filename.dirname file)) ["Rqe";"Jordan"] ->
        refinement_theorem (Filename.basename(Filename.dirname file)) (concl stock) scope printed g ts
    | "TAC_PROOF",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_tuple [asl;g];_};t];_}]
        when list_items asl=Some [] ->
        proved_sketch ~expected:(concl stock) ~scope ~printed g t
    | "PROVE",[{pexp_desc=Pexp_tuple [g;t];_}] ->
        (* The older HOL wrapper in the transcendence article permits
           assumptions. Check these against the complete original sequent. *)
        if hyp stock=[] then proved_sketch ~expected:(concl stock) ~scope ~printed g t
        else rule "UNDISCH" rhs
    | ("inner_space_prove"|"full_inner_space_prove" as wrapper),
      [{pexp_desc=Pexp_tuple [statement;tactic];_}]
        when Filename.check_suffix file "Functionspaces/cfunspace.ml" ->
        (* The original wrapper inserts the inner-space premise before prove. *)
        let parser=if wrapper="inner_space_prove" then "inner_space_parse" else "full_inner_space_parse" in
        let goal=call (ident "gimp_imp") [call (ident parser) [statement]] in
        proved_sketch ~expected:(concl stock) ~scope ~printed goal tactic
    | "CONJS",[_] when Filename.check_suffix file "Functionspaces/cfunspace.ml" ->
        rule "conjunction fold" rhs
    | "prove_thm",[{pexp_desc=Pexp_tuple [{pexp_desc=Pexp_constant(Pconst_string _);_};g;t];_}]
    | ("prove",[ {pexp_desc=Pexp_tuple [g;t];_} ])
    | ("time",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
                {pexp_desc=Pexp_tuple [g;t];_}]) ->
        proved_sketch ~expected:(concl stock) ~scope ~printed g t
    | "o",[{pexp_desc=Pexp_ident {txt=Longident.Lident "GEN_ALL";_};_};
           {pexp_desc=Pexp_ident {txt=Longident.Lident "prove";_};_};
           {pexp_desc=Pexp_tuple [g;t];_}]
    | "GEN_ALL",[{pexp_desc=Pexp_apply(
           {pexp_desc=Pexp_ident {txt=Longident.Lident "prove";_};_},
           [Nolabel,{pexp_desc=Pexp_tuple [g;t];_}]);_}] when hyp stock=[] ->
        (* GEN_ALL quantifies the free variables of the proved statement.
           Recover precisely those introductions before the author's tactics. *)
        let tm,steps=proof_steps ~scope ~printed g t in
        let vs=frees tm and expected=concl stock in
        ignore(miz3_invented_inst (list_mk_forall(vs,tm)) expected);
        let intro=match vs with
          | [] -> []
          | _ -> let n=List.length vs in
                 [Tac(Printf.sprintf "REPLICATE_TAC %d GEN_TAC" n,REPLICATE_TAC n GEN_TAC)] in
        tactic_sketch (tree expected (intro @ steps))
    | "UNDISCH",[inner] ->
        (match hyp stock,arguments inner [] with
         | [p],(("prove"|"PROVE"),[{pexp_desc=Pexp_tuple [g;t];_}]) ->
             let expected=mk_imp(p,concl stock) in
             (try match proved_sketch ~expected ~scope ~printed g t with
                | Sketch(_,step) -> Sketch("UNDISCH",step)
                | _ -> rule "rule" rhs
              with Failure _ | Noparse -> rule "rule" rhs)
         | _ -> rule "rule" rhs)
    | "o",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "UNDISCH";_};_};
           {pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
           {pexp_desc=Pexp_tuple [g;t];_}] ->
        (match hyp stock with
         | [premise] ->
             let expected=mk_imp(premise,concl stock) in
             Sketch("UNDISCH",finish (snd (proof ~expected ~scope ~printed g t)))
         | _ -> failwith "UNDISCH source has an unexpected hypothesis set")
    | ("o",[{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "CONJ_PAIR";_};_};
             {pexp_desc=Pexp_ident {Location.txt=Longident.Lident "prove";_};_};
             {pexp_desc=Pexp_tuple [g;t];_}]) when List.length b.names = 2 ->
        let key = file,rhs.pexp_loc.Location.loc_start.Lexing.pos_cnum,occurrence,Digest.string (text rhs) in
        let combined,subtree = match Hashtbl.find_opt shared key with
          | Some x -> x | None -> let x = proof g t in Hashtbl.add shared key x; x in
        let i = b.index in
        let select = if i=0 then CONJUNCT1 else CONJUNCT2 in
        let claim = concl (select (ASSUME combined)) in
        let expected = concl stock in
        let types = miz3_invented_inst claim expected in
        let accept,rule = if types=[] then ACCEPT_TAC,"ACCEPT_TAC"
                          else MIZ3_HOL_RULE,"MIZ3_HOL_RULE" in
        let tactic = SUBGOAL_THEN combined (accept o select) in
        let _,goals,_ = tactic ([],expected) in
        if goals <> [[],combined] then failwith "unexpected shared proof projection";
        let which = if i=0 then "CONJUNCT1" else "CONJUNCT2" in
        let forward = "(" ^ rule ^ " o " ^ which ^ ")" in
        let justification = "SUBGOAL_THEN (" ^ text g ^ ") " ^ forward in
        let projection = Prooftree(([],expected),(justification,tactic),[subtree]) in
        if types=[] then Sketch("projection",finish projection) else
        let premise_rule s = if s=justification then Some forward else None in
        (match Miz3_readable.checked !check_reader (Miz3_readable.render ~premise_rule None) projection with
         | Ok step -> Sketch("readable-structured",step)
         | Result.Error _ ->
             (* Instantiate the projection of the proved conjunction. Type
                instantiation on a temporary assumption also changes that
                assumption, which prevents SUBGOAL_THEN from discharging it. *)
             let _,_,premise = finish subtree in
             let fact = match premise with
               | Have(t,_,just) -> rewrap_step (step_of_substep !proof_indent (Have(t,["sufficient"],just)))
               | _ -> failwith "expected a proved conjunction" in
             let apply facts = accept (select (hd facts)) in
             let close = rewrap_step (step_of_substep "" (Qed(By([Tactic(forward,apply);Label "sufficient"],[],false)))) in
             let start = step_of_substep "" Bracket_proof in
             Sketch("projection",step_of_substep "" (Have(expected,[],Proof(Some start,[fact;close],None)))))
    | "CONJ_PAIR",[_] when b.layout=Tuple && List.length b.names=2 ->
        rule "projection" (call (ident (if b.index=0 then "fst" else "snd")) [rhs])
    | ("OBJECTIFY" | "OBJECTIFY_RTC" | "OBJECTIFY_RTCP" as generator),
      [defs;{pexp_desc=Pexp_constant(Pconst_string(name,_,_));_};law]
      when Filename.basename(Filename.dirname file)="Arithmetic" &&
           b.layout=Tuple && List.length b.names=2 && List.hd b.names=name ->
        (* The first return is the new HOL definition itself. The paired
           correctness theorem is a distinct proof obligation. *)
        if b.index=0 && List.exists (fun d -> dest_thm d=dest_thm stock) !the_definitions
        then Declaration(generator ^ "/new_definition",text rhs)
        else if b.index=1 && generator="OBJECTIFY" then
          (* Replay the three conversions on the existing definition.
             The generator's paired correctness result is never a premise. *)
          let args=text(printed defs) and theorem=text(printed law) in
          let first="REWRITE_CONV ([Miz3_import_facts.definition " ^ Printf.sprintf "%S" name ^
            "; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ (" ^ args ^ "))" in
          let last="GEN_REWRITE_CONV I [GSYM (" ^ theorem ^ ")]" in
          let code="(CONV_TAC (LAND_CONV (" ^ first ^ " THENC " ^
            "REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC " ^ last ^ ")) THEN REFL_TAC)" in
          let steps=[Tac("REPEAT (GEN_TAC ORELSE DISCH_TAC)",REPEAT (GEN_TAC ORELSE DISCH_TAC));
                     Tac(code,exec_tactic code)] in
          tactic_sketch (tree (concl stock) steps)
        else if b.index=1 then
          (* The closure generators take the one-step correctness theorem
             and the source characterization of the relation as arguments. *)
          let closure=if generator="OBJECTIFY_RTC" then "ARITH_RTC"
                      else "ARITH_RTC_PARAMETRIZED" in
          let code="REWRITE_TAC [Miz3_import_facts.definition " ^ Printf.sprintf "%S" name ^
            "; HOLDS_FORMSUBST; MATCH_MP " ^ closure ^ " (" ^ text(printed defs) ^
            "); termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL; (" ^
            text(printed law) ^ ")]" in
          tactic_sketch (tree (concl stock) [Tac(code,exec_tactic code)])
        else failwith (generator ^ " returned no matching HOL definition for " ^ name)
    | "itlist",[combine;items;base] ->
        (* itlist (CONJ o f) [a;b] c proves f a /\ (f b /\ c).
           Peeling composition preserves its parsed associativity. Reusing the
           original lexical scope once avoids re-proving a shared local lemma
           for every element of the list. *)
        let rec component op x = match arguments op [] with
          | "CONJ",[] -> Some x
          | "o",[outer;inner] -> component outer (call inner [x])
          | _ -> None in
        (match component combine base with
         | None -> failwith "unsupported HOL theorem fold"
         | Some _ ->
             match list_items items with
             | Some xs when rhs==body && hyp stock=[] ->
                 let leaf x =
                   let expr=text x in
                   Tac(quoted_tactic expr,exec_tactic ("MIZ3_HOL_RULE (" ^ expr ^ ")")) in
                 let branch x rest =
                   let fact=Option.get (component combine x) in
                   [Tac("CONJ_TAC",CONJ_TAC);Par[[leaf fact];rest]] in
                 tactic_sketch (tree (concl stock) (List.fold_right branch xs [leaf base]))
             | _ -> rule "conjunction fold" rhs)
    | "WZ_MAXIMA_PROVE",[index;summand;assumptions]
      when b.layout=Single && Filename.basename(Filename.dirname file)="WZ" ->
        (* Save the computed recurrence. HOL reconstructs the proof by
           checking that certificate with the original WZ rule. *)
        let generated=call (ident "WZ_MAXIMA_CERTIFICATE") [index;summand] in
        let ratio,coefficients=execute_into Miz3_input_values.recurrence_certificate
          (scope(call (helper "store_recurrence_certificate") [generated])) in
        let quotation term = call (ident "parse_term") [str (string_of_term term)] in
        let proof=call (ident "WZ_PROVE")
          [index;summand;quotation ratio;list(List.map quotation coefficients);assumptions] in
        rule "Wilf-Zeilberger certificate" (scope proof)
    | "mk_harmonic",[{pexp_desc=Pexp_constant(Pconst_integer(_,None));_}]
      when Filename.check_suffix file "100/piseries.ml" ->
        rule "harmonic sum conversion" rhs
    | "prove_general_recursive_function_exists",[goal] when fst(arguments goal [])="parse_term" ->
        rule "recursive existence" rhs
    | "time",f::_::_ when Miz3_source_expression.rule (fst (arguments f [])) ->
        rule "timed rule" rhs
    | "o",[left;right;arg] when fst(arguments left [])="EQT_ELIM" &&
        fst(arguments arg [])="parse_term" && fst(arguments right [])="REWRITE_CONV" ->
        (* EQT_ELIM turns a conversion to truth into a proof of its input.
           Use the original rewrite theorems directly on the returned claim. *)
        (match arguments right [] with
         | _,[lemmas] when hyp stock=[] ->
             let label="REWRITE_TAC " ^ text(printed lemmas) in
             let goal=concl stock in
             let candidate=Prooftree(([],goal),(label,exec_tactic label),[]) in
             (match Miz3_readable.checked ~step_seconds:4 !check_reader (Miz3_readable.render None) candidate with
              | Ok step -> Sketch("readable-direct",step)
              | Result.Error _ -> rule "rewrite conversion" rhs)
         | _ -> rule "rewrite conversion" rhs)
    | "o",[left;({pexp_desc=Pexp_ident {Location.txt=Longident.Lident "REFL";_};_} as refl);arg]
        when unary_theorem_rule left && fst(arguments arg [])="parse_term" ->
        rule "reflexivity rule composition" (call left [call refl [arg]])
    | "o",[left;({pexp_desc=Pexp_ident name;_} as proc);arg]
        when (fst(arguments arg [])="parse_term" && Miz3_source_expression.rule (Longident.last name.txt)) ||
             (unary_theorem_rule left &&
              List.mem (Longident.last name.txt) ["ARITH_RULE";"INT_ARITH";"REAL_ARITH";"TAUT"]) ->
        (* A source transformer may specialize, normalize and discharge the
           output of a decision procedure. Try that same procedure on the
           closed form of the returned theorem, including all its hypotheses. *)
        let goal=concl(DISCH_ALL stock) and label=text proc in
        let tac=fun (_,target as g) -> MIZ3_HOL_RULE ((exec_conv label) target) g in
        let candidate=Prooftree(([],goal),(label,tac),[]) in
        (match Miz3_readable.checked ~step_seconds:4 !check_reader (Miz3_readable.render None) candidate with
         | Ok step -> Sketch((if hyp stock=[] then "readable-direct" else "UNDISCH"),step)
         | Result.Error _ -> rule "rule composition" rhs)
    | "o",[left;right;premise] when unary_theorem_rule left && unary_theorem_rule right &&
        (match premise.pexp_desc with Pexp_ident _ -> true | _ -> registered_premise premise) ->
        let name=text premise and goal=concl(DISCH_ALL stock) in
        let code="MESON_TAC [" ^ name ^ "]" in
        let candidate=Prooftree(([],goal),(code,exec_tactic code),[]) in
        let render=Miz3_readable.render ~format_tactic:(fun _ -> "MESON_TAC, " ^ name) None in
        (match Miz3_readable.checked ~step_seconds:1 !check_reader render candidate with
         | Ok step -> Sketch((if hyp stock=[] then "readable-direct" else "UNDISCH"),step)
         | Result.Error _ ->
             let rec apply expr arg = match arguments expr [] with
               | "o",[l;r] -> apply l (apply r arg)
               | _ -> call expr [arg] in
             rule "rule composition" (apply left (apply right premise)))
    | "o",[rule;tail;{pexp_desc=Pexp_tuple [g;t];_}]
        when single_result && unary_theorem_rule rule && Option.is_some(rules_before_prove tail) ->
        let rules=rule::Option.get(rules_before_prove tail) in
        let before,subproof=proof ~scope ~printed g t in
        let goal=concl(DISCH_ALL stock) in
        let result=if aconv before goal then tactic_sketch subproof else
          let rec print_rule step = match arguments step [] with
            | "o",[left;right] -> print_rule left ^ " o " ^ print_rule right
            | _ -> text (printed step) in
          let rules=String.concat " o " (List.map print_rule rules) in
          let count=List.length(hyp stock) in
          let forward=if count=0 then "(ACCEPT_TAC o (" ^ rules ^ "))" else
            "MIZ3_HOL_POST_RULE " ^ string_of_int count ^ " (" ^ rules ^ ")" in
          let backward="SUBGOAL_THEN (" ^ text(printed g) ^ ") (" ^ forward ^ ")" in
          let tree=Prooftree(([],goal),(backward,exec_tactic backward),[subproof]) in
          (* The preceding declarative claim supplies the proved theorem. It
             need not be quoted again in the final justification. Keep the
             real backward tactic in the tree for the upstream printer. *)
          let premise_rule s=if s=backward then Some forward else None in
          let render=Miz3_readable.render ~premise_rule None in
          (match Miz3_readable.checked !check_reader render tree with
           | Ok step -> Sketch("readable-structured",step)
           | Result.Error _ -> tactic_sketch tree) in
        (match result with
         | Sketch(_,step) when hyp stock<>[] -> Sketch("UNDISCH",step)
         | result -> result)
    | "funpow",[{pexp_desc=Pexp_constant(Pconst_integer(n,None));_};
                   {pexp_desc=Pexp_ident _;_};{pexp_desc=Pexp_ident _;_}]
        when Option.fold ~none:false ~some:(fun k -> k>=0) (int_of_string_opt n) ->
        rule "iterated theorem rule" rhs
    | ("CVECTOR_MAP_PROPERTY"|"VECTOR_MAP_PROPERTY"),goal::_
        when b.layout=Single && fst(arguments goal [])="parse_term" ->
        rule "pointwise theorem lifting" rhs
    | _ when Miz3_source_expression.applied_rewrite_conversion body -> rule "composed rewrite conversion" rhs
    | _ when (match body.pexp_desc with
        | Pexp_apply({pexp_desc=Pexp_ident {Location.txt=Longident.Ldot(_,name);_};_},_) ->
            Miz3_source_expression.rule name
        | _ -> false) -> rule "qualified theorem rule" rhs
    | head,_ when Miz3_source_expression.rule head -> rule "rule" rhs
    | _ when List.mem (fst (arguments (result_body rhs) []))
        ["INT_OF_REAL_THM";"MATCH_MP";"GSYM";"REWRITE_RULE";"ITAUT";"TAUT";"INT_ARITH";"HAS_SIZE_DIMINDEX_RULE";
         "EQ_MP";"SPEC";"SPECL";"ISPEC";"ISPECL";"DISCH_ALL";"MK_ABS";"SYM";"GENL";"end_itlist";"CONJUNCT1";"CONJUNCT2";"CONV_RULE";"SPEC_ALL";
         "distinctness";"injectivity";"cases";"prove_cases_thm";"prove_constructors_distinct";"prove_constructors_injective";"derive_strong_induction";"PROVER9";"HOL_RULE";"MTAUT";"PRED_TAUT";"compute_year_doomsday";"compute_cumdays";"CONJ";"GEN_ALL";"ARITH_RULE";"REAL_ARITH"] -> rule "rule" rhs
    | _,[] when b.layout=Single &&
        (match body.pexp_desc with Pexp_ident _ -> true | _ -> false) ->
        let registered=hyp stock=[] && List.exists (fun th -> th==stock) !the_definitions in
        if not registered then rule "alias" rhs else
        let visible=ref true in
        !check_reader (fun () ->
          visible:=(try dest_thm (exec_thm (text body))=dest_thm stock
                    with Failure _ | Noparse | Not_found -> false));
        if !visible then rule "alias" rhs else
        let constant=miz3_definition_name stock in
        let code=Printf.sprintf "MIZ3_HOL_DEFINITION %S" constant in
        tactic_sketch (Prooftree(([],concl stock),(code,MIZ3_HOL_DEFINITION constant),[]))
    | ("map",[_;_] | ("CONJUNCTS"|"GCONJUNCTS"),[_]) when b.layout = Fixed_list ->
        rule "list projection" (nth rhs b.index)
    | "o",[mapping;{pexp_desc=Pexp_ident {Location.txt=Longident.Lident "CONJUNCTS";_};_};_]
      when b.layout=Fixed_list && fst (arguments mapping [])="map" ->
        rule "mapped conjunction projection" (nth rhs b.index)
    | "o",_ when Option.is_some normalized ->
        let pair=Option.get normalized in
        let goal,tactic=match pair.pexp_desc with
          | Pexp_tuple [g;t] -> g,t
          | _ -> call (ident "fst") [pair],call (ident "snd") [pair] in
        let combined,subproof=proof ~scope ~printed goal tactic in
        (* The quantified conjunction proves each projection. Keep the
           original tactic in the premise and cite that fact for this field. *)
        let tactic=SUBGOAL_THEN combined (fun theorem -> MESON_TAC [theorem]) in
        let label=protected_tactic ("SUBGOAL_THEN (" ^ text(printed goal) ^ ") (fun th -> MESON_TAC [th])") in
        let proof=Prooftree(([],concl stock),(label,tactic),[subproof]) in
        let premise_rule s=if s=label then Some "MESON_TAC" else None in
        (match Miz3_readable.checked !check_reader (Miz3_readable.render ~premise_rule None) proof with
         | Ok step -> Sketch("readable-structured",step)
         | Result.Error _ -> tactic_sketch proof)
    | _,_ when b.layout=Single &&
        (match rhs.pexp_desc with
         | Pexp_apply(fn,[Nolabel,premise]) when registered_premise premise -> unary_theorem_rule fn
         | _ -> false) ->
        rule "theorem transformation" rhs
    | _ when b.layout=Single && theorem_transformer b.names rhs ->
        rule "theorem transformation" rhs
    | _ when single_result && literal_integer_rule rhs ->
        rule "integer computation" rhs
    | (head,_) -> (match conversion_alias file rhs with
        | Some expression -> rule "conversion alias" expression
        | None -> failwith ("unsupported HOL theorem expression: " ^ head))

  let binding file line column name =
    match Hashtbl.find_opt (bindings file) (line,column,name) with
    | Some b -> b | None -> failwith "unrecognized HOL binding pattern"

  let bind_local_initializers b rhs =
    match b.local_initializers with
    | [] -> rhs
    | values ->
        let binding (name,expr) = Vb.mk (Pat.var (Location.mknoloc name)) expr in
        Exp.let_ Nonrecursive (List.map binding values) rhs

  let import ~file ~line ~column ~name ~occurrence ~stock =
    let b = binding file line column name in
    let rhs = bind_local_initializers b (input_expression b) in
    import_rhs ~file ~occurrence ~stock b (qualify_rhs ~source_opens:b.opens name rhs)
end;;

(* Interactive entry point. For rebound names the batch driver uses the
   precise source position and captured OCaml environment instead. *)
let miz3_of_hol_extended filename name =
  let matches = Hashtbl.fold (fun (line,column,n) _ found ->
    if n = name then (line,column)::found else found)
      (Miz3_hol_input.bindings filename) [] in
  match matches with
  | [line,column] ->
      let stock = exec_thm name in
      let imported = Miz3_hol_input.import ~file:filename ~line ~column ~name ~occurrence:0 ~stock in
      (match imported with
       | Miz3_hol_input.Native text ->
           let proved=thm_of_string text in
           if hyp proved <> hyp stock || not (aconv (concl proved) (concl stock))
           then failwith ("native quotation differs from the original theorem: " ^ name);
           imported
       | Miz3_hol_input.Sketch("UNDISCH",(_,_,Have(t,_,_))) when
           hyp stock <> [] && aconv (concl (DISCH_ALL stock)) t -> imported
       | Miz3_hol_input.Sketch(_,(_,_,Have(t,_,_))) when hyp stock = [] && aconv (concl stock) t -> imported
       | Miz3_hol_input.Declaration _ -> imported
       | _ -> failwith ("sketch differs from the currently bound theorem: " ^ name))
  | [] -> failwith ("HOL binding not found: " ^ name)
  | _ -> failwith ("ambiguous HOL binding; supply source position: " ^ name);;

(* A .miz file is ordinary input to check_file or thm_of_string. *)
let miz3_of_hol_text filename name =
  match miz3_of_hol_extended filename name with
  | Miz3_hol_input.Native text -> text
  | Miz3_hol_input.Sketch(_,step) -> string_of_miz3_theorem step
  | Miz3_hol_input.Declaration(head,_) ->
      failwith (name ^ " is a " ^ head ^ " declaration");;

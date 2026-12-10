(* A list induction in an executed Miz3 proof tree gives both its predicate
   and its source simplification rules. Reassemble the cases as native Miz3.
   The caller checks the resulting text before selecting this presentation. *)
needs "miz3/miz3_readable.ml";;

module Miz3_readable_list = struct
  let induction s = s="LIST_INDUCT_TAC" || s="MATCH_MP_TAC list_INDUCT"
  let unsupported () = failwith "no readable list proof"
  let rec locate vars prefix = function
    | Prooftree(([],g),(s,_),_) as t when induction s -> List.rev vars,List.rev prefix,g,t
    | Prooftree(([],g),("GEN_TAC",_),[child]) when prefix=[] ->
        let x,body=dest_forall g in
        if snd(goal_of_prooftree child)<>body then unsupported ();
        locate (x::vars) [] child
    | Prooftree(([],_),(s,_),[child])
        when List.length prefix<3 && (s="MATCH_MP_TAC SELECT_UNIQUE" ||
                                       String.starts_with ~prefix:"REWRITE_TAC [" s) ->
        locate vars (s::prefix) child
    | _ -> unsupported ()

  let rec instructions = function
    | Open_goal _ -> unsupported ()
    | Prooftree(_,(s,_),children) -> s::List.concat_map instructions children

  let rewrite_names s =
    match String.index_opt s '[' with
    | Some i when String.ends_with ~suffix:"]" s &&
        List.mem (String.trim(String.sub s 0 i))
          ["SIMP_TAC";"ASM_SIMP_TAC";"REWRITE_TAC";"ASM_REWRITE_TAC"] ->
        let names=String.split_on_char ';' (String.sub s (i+1) (String.length s-i-2)) in
        List.filter (fun n -> n<>"" && String.for_all (function
          | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false) n)
          (List.map String.trim names)
    | _ -> []

  let beta tm = rhs(concl(REDEPTH_CONV BETA_CONV tm))
  let identifier = Miz3_readable.name
  let binder = Miz3_readable.binder
  let print = Miz3_readable.print
  let header = Miz3_readable.header
  let let_line v = "  let " ^ identifier v ^ " be " ^ string_of_type(type_of v) ^ ";"

  (* Check each proposed closing justification with exactly the assumptions
     available in that case. Remove source lemmas one at a time, retaining a
     deletion only when the smaller justification still closes the goal. *)
  let close_case rules allow_set asm goal =
    let assumptions=List.map (fun (l,t) -> l,ASSUME t) asm in
    let succeeds set rules =
      let simp=SIMP_TAC (List.map snd assumptions @ List.map snd rules) in
      let tac=if set then simp THEN SET_TAC [] else simp in
      try let _,open_goals,_=(TIMED_TAC 2 (tac THEN NO_TAC)) (assumptions,goal) in
          open_goals=[]
      with Failure _ | Timeout -> false in
    let set = if succeeds false rules then false
      else if allow_set && succeeds true rules then true else unsupported () in
    let minimal=List.fold_left (fun current (name,_) ->
      let smaller=List.filter (fun (n,_) -> n<>name) current in
      if succeeds set smaller then smaller else current) rules rules in
    let names=List.map fst minimal and labels=List.map fst asm in
    if set then begin
      if labels<>[] then unsupported ();
      if names=[] then "SET_TAC []" else
      "(SIMP_TAC [" ^ String.concat "; " names ^ "] THEN SET_TAC [])"
    end else String.concat ", " ("SIMP_TAC"::names@labels)

  let generate tree =
    let vars,prefix,target,body=locate [] [] tree in
    let claim=snd(goal_of_prooftree tree) in
    if frees claim<>[] then unsupported ();
    let variable,predicate=dest_forall (beta target) in
    let element=match dest_type(type_of variable) with
      | "list",[ty] -> ty | _ -> unsupported () in
    if not (subset (subtract (frees predicate) [variable]) vars) then unsupported ();
    let source=instructions body in
    let names=List.sort_uniq String.compare (List.concat_map rewrite_names source) in
    if List.length names>18 then unsupported ();
    let rules=List.map (fun n -> n,exec_thm n) names in
    let allow_set=List.mem "SET_TAC []" source in
    let used=vars@[variable] in
    let fresh vs n ty=variant vs (mk_var(n,ty)) in
    let p=fresh used "P" (mk_fun_ty (type_of variable) bool_ty) in
    let h=fresh (p::used) "h" element in
    let k=fresh (h::p::used) "k" element in
    let t=fresh (k::h::p::used) "t" (type_of variable) in
    let nil=mk_list([],element) in
    let instance x=vsubst [x,variable] predicate in
    let app x=print (mk_comb(p,x)) in
    let quantified vs q=if vs=[] then q else
      "!" ^ String.concat " " (List.map identifier vs) ^ ". " ^ q in
    let case label vs x =
      "  (" ^ quantified vs (app x) ^ ") [" ^ label ^ "] by " ^
      close_case rules allow_set [] (instance x) ^ ";" in
    let after_cons=mk_cons h t in
    let initial=case "empty" [] nil in
    let nested=List.exists induction (List.tl source) &&
               List.mem "DISCH_THEN (K ALL_TAC)" source in
    let cases,join=if nested then
      [case "singleton" [h] (mk_cons h nil);
       case "longer" [h;k;t] (mk_cons h (mk_cons k t));
       "  " ^ quantified [h;t] (app after_cons) ^ " [cons]";
       "    by GEN_TAC THEN LIST_INDUCT_TAC, singleton, longer;"],
      "LIST_INDUCT_TAC, empty, cons"
    else
      ["  now [step]"; "  " ^ let_line h; "  " ^ let_line t;
       "    assume " ^ app t ^ " [ih];";
       "    thus " ^ app after_cons ^ " by " ^
          close_case rules allow_set ["ih",instance t] (instance after_cons) ^ ";";
       "  end;"],
      "MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step" in
    let ending=if prefix=[] then ["qed by " ^ join ^ ";"] else
      let lab=if List.mem "MATCH_MP_TAC SELECT_UNIQUE" prefix then "unique" else "all_lists" in
      ["  " ^ quantified [variable] (app variable) ^ " [" ^ lab ^ "] by " ^ join ^ ";";
       "qed by " ^ String.concat " THEN " (prefix@["BETA_TAC"]) ^ ", " ^ lab ^ ";"] in
    String.concat "\n" ([header claim;"proof"] @ List.map let_line vars @
      ["  set " ^ identifier p ^ " = (\\" ^ binder variable ^ ". " ^ print predicate ^ ");";initial]
      @ cases @ ending) ^ "\n"
end;;

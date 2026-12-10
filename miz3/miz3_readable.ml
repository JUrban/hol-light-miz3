(* Present an executed HOL proof as native Miz3. A tactic is retained in the
   justification of the claim it proves. Scope and branch structure come from
   HOL goals and hypotheses, independently of the mathematical development. *)
needs "miz3/miz3_of_hol.ml";;

module Miz3_readable = struct
  let unsupported () = failwith "no structured presentation"
  let name = fst o dest_var
  let binder v = name v ^ ":" ^ string_of_type(type_of v)
  let print tm = String.trim(miz3_compact_term1 "" 0 tm)
  let claim tm =
    let s=print tm in if String.ends_with ~suffix:"]" s then "(" ^ s ^ ")" else s
  let header tm =
    let tm=miz3_printable_term tm in
    let vs,body=strip_forall tm in
    if vs=[] then claim body else
    let typed="!" ^ String.concat " " (List.map (fun v -> "("^binder v^")") vs) ^
      ". (" ^ print body ^ ")" in
    let inferred=claim tm in
    if String.length inferred<String.length typed then inferred else typed
  let let_groups groups = List.map (fun vs ->
    "let " ^ String.concat " " (List.map name vs) ^ " be " ^
    string_of_type(type_of(List.hd vs)) ^ ";") groups

  (* Each let consumes the next universal quantifier in the thesis. Group
     adjacent variables of one type without changing their binder order. *)
  let quantified_lets vars =
    let group v = function
      | (w::_ as vs)::rest when type_of v=type_of w -> (v::vs)::rest
      | groups -> [v]::groups in
    let_groups (List.fold_right group vars [])
  let indent = List.map (fun s -> "  " ^ String.concat "\n  " (String.split_on_char '\n' s))
  let assumptions (asl,_) = List.rev_map (concl o snd) asl
  let difference xs ys = List.filter (fun x -> not(List.exists (aconv x) ys)) xs
  let same xs ys = difference xs ys=[] && difference ys xs=[]
  let labels context ts = List.map (fun t ->
    snd(List.find (fun (u,_) -> aconv u t) context)) ts
  let cite tac labs = String.concat ", " (tac::labs)
  let cites_context s =
    not(List.exists (fun prefix -> String.starts_with ~prefix s)
      ["MATCH_MP_TAC ";"EQ_TAC";"CONJ_TAC";"AP_TERM_TAC";"INDUCT_TAC";"LIST_INDUCT_TAC";"REWRITE_TAC ["])
  let routine_rewrite s = List.exists (fun prefix -> String.starts_with ~prefix s)
    ["ASM_REWRITE_TAC ";"REWRITE_TAC ";"ASM_SIMP_TAC ";"SIMP_TAC "]
  let closes_by tac goal =
    try let _,gs,_=(TIMED_TAC 1 (tac THEN NO_TAC)) goal in gs=[]
    with Failure _ | Timeout -> false
  let leaf_labels s tac (asl,w) context =
    let original=List.rev asl in
    let closes rows=closes_by tac (List.rev rows,w) in
    let kept=if not(routine_rewrite s) || original=[] then original else if closes [] then []
      else if List.length original>5 then original else
        List.fold_left (fun rows row ->
          let smaller=List.filter (fun other -> other!=row) rows in
          if closes smaller then smaller else rows) original original in
    labels context (List.map (concl o snd) kept)
  type ending = By of string | End
  let finish = function By j -> "qed by " ^ j ^ ";" | End -> "end;"
  let assertion head (lines,last) = match lines,last with
    | [],By just -> [head ^ " by " ^ just ^ ";"]
    | _ -> [head;"proof"] @ indent lines @ [finish last]

  (* Consecutive reductions in one scope are a forward calculation. Only
     lift complete justified facts. A let, assume, thus, case or nested
     proof belongs to its original block. *)
  let intermediate head (lines,last as proved) =
    let flat_fact line = match lex2 line with
      | (_,Resword w,_)::_ when mem w mizar_words -> false
      | tokens ->
          List.exists (function _,Resword "by",_ -> true | _ -> false) tokens &&
          (match List.rev tokens with (_,Resword ";",_)::_ -> true | _ -> false) in
    match last with
    | By just when List.for_all flat_fact lines -> lines @ [head ^ " by " ^ just ^ ";"]
    | _ -> assertion head proved

  (* In a case lemma, an unused induction hypothesis can be left out. A
     now-block then proves the stronger case, and the final induction step is
     rechecked with that stronger premise. Keep introductions in the actual
     theorem goal, including implications with an unused antecedent. *)
  let used_introductions introductions (lines,last) =
    let tokens=lex2(String.concat "\n" (finish last::lines)) in
    List.filter (fun (line,lab) -> match lab with
      | None -> true
      | Some l -> List.exists (function _,Ident n,_ -> n=l | _ -> false) tokens)
      introductions |> List.map fst

  (* HOL can introduce several variables and hypotheses in one tactic.
     Consume the actual quantifiers and implications until the child matches. *)
  type introduction = Variables of term list | Premise of term * term list
  let introduced g child =
    let extra=difference (assumptions child) (assumptions g) in
    let rec peel w remaining =
      if aconv w (snd child) && remaining=[] then []
      else if is_forall w then
        let v,b=dest_forall w in (match peel b remaining with
          | Variables vs::rest -> Variables(v::vs)::rest
          | rest -> Variables[v]::rest)
      else if is_imp w then
        let p,q=dest_imp w in
        let parts=if List.exists (aconv p) remaining then [p] else conjuncts p in
        if difference parts remaining<>[] then unsupported ();
        Premise(p,parts)::peel q (difference remaining parts)
      else unsupported () in
    if difference (assumptions g) (assumptions child)<>[] then unsupported ();
    peel (snd g) extra

  let witness g child =
    let v,b=dest_exists(snd g) in
    let _,inst,_=term_match [] b (snd child) in
    let t=rev_assoc v inst in
    if not(aconv (vsubst [t,v] b) (snd child)) then unsupported (); t

  let render share_premise tree =
    let cite tactic labs = match share_premise with
      | None -> cite tactic labs
      | Some used when not !used -> cite tactic labs
      | Some _ ->
          let unique=List.fold_left (fun seen lab ->
            if List.mem lab seen then seen else lab::seen) [] labs in
          cite tactic (List.rev unique) in
    let used=Hashtbl.create 16 in
    let label stem =
      let n=1+Option.value (Hashtbl.find_opt used stem) ~default:0 in
      Hashtbl.replace used stem n;
      if n=1 then stem else stem ^ string_of_int n in
    let add_ass context stem tm =
      let l=label stem in "assume " ^ claim tm ^ " [" ^ l ^ "];",(tm,l)::context in
    let goal=goal_of_prooftree in
    let scope context g child stem =
      let vars=difference (miz3_goal_frees child) (miz3_goal_frees g)
      and extra=difference (assumptions child) (assumptions g) in
      let statements,context=List.fold_left (fun (acc,c) a ->
        let line,c'=add_ass c stem a in (line,Some(snd(List.hd c')))::acc,c') ([],context) extra in
      List.map (fun line -> line,None) (let_groups (miz3_group_vars vars)) @ List.rev statements,context in
    let intros context sequence =
      List.fold_left (fun (lines,c) -> function
        | Variables vs -> lines @ quantified_lets vs,c
        | Premise(p,parts) ->
            let line,c'=add_ass c "hyp" p in
            if parts=[p] then lines@[line],c' else
            let parent=snd(List.hd c') in
            (match share_premise with
             | Some used ->
                 used:=true;
                 lines@[line],List.fold_left (fun c part -> (part,parent)::c) c' parts
             | None -> List.fold_left (fun (lines,c) part ->
                 let l=label "part" in
                 lines@[claim part ^ " [" ^ l ^ "] by MESON_TAC, " ^ parent ^ ";"],(part,l)::c)
                 (lines@[line],c') parts)) ([],context) sequence in
    let consider context g cg =
      let given,target=dest_imp(snd g) in
      if not(aconv target (snd cg)) then unsupported ();
      let new_facts=difference (assumptions cg) (assumptions g) in
      let extra_vars=difference (miz3_goal_frees cg) (miz3_goal_frees g) in
      let premise,c=add_ass context "given" given in
      let given_label=snd(List.hd c) in
      let choose (lines,c,used,facts) p =
        let vs,pred=strip_exists p in
        let match_fact a =
          let _,theta,_=term_match [] pred a in
          let ws=List.map (fun v ->
            try rev_assoc v theta with Failure _ -> v) vs in
          if List.exists (fun v -> not(is_var v && mem v extra_vars)) ws ||
             not(aconv (vsubst (List.combine ws vs) pred) a) then unsupported ();
          a,ws in
        let a,ws=tryfind match_fact new_facts in
        let l=label "given_fact" in
        let start=if ws=[] then "" else "consider " ^
          String.concat " " (List.map name ws) ^ " such that " in
        (lines@[start ^ claim a ^ " [" ^ l ^ "] by MESON_TAC, " ^ given_label ^ ";"],
         (a,l)::c,ws@used,a::facts) in
      let lines,c,used,facts=List.fold_left choose ([premise],c,[],[]) (conjuncts given) in
      if used=[] || not(same extra_vars used && same new_facts facts) then unsupported ();
      lines,c in
    let steps=ref 0 in
    let rec body context t =
      incr steps; if !steps>180 then unsupported ();
      match t with
      | Open_goal _ -> unsupported ()
      | Prooftree(g,(s,tactic),children) ->
        let w=snd g and asm=assumptions g in
        let refs=labels context asm in
        let sub role child =
          let childgoal=goal child in
          let reuse=List.find_opt (fun (p,_) -> aconv p (snd childgoal)) context in
          match reuse with Some(_,l) -> [],l | None ->
          let l=label role in
          match child with
          | Prooftree(_,_,[rest]) when (role="forward" || role="backward") &&
              (try introduced childgoal (goal rest)<>[] with Failure _ -> false) ->
              let lines,c=intros context (introduced childgoal (goal rest)) in
              let result=assertion ("thus " ^ claim(snd(goal rest))) (body c rest) in
              ["now [" ^ l ^ "]"] @ indent (lines@result) @ ["end;"],l
          | _ ->
          let introductions,inner=scope context g childgoal "hyp" in
          let proved=body inner child in
          let introductions=used_introductions introductions proved in
          let fact=claim(snd childgoal) in
          let head=fact ^ " [" ^ l ^ "]" in
          let lines=if introductions=[] then
              (if role="sufficient" then intermediate else assertion) head proved
            else ["now [" ^ l ^ "]"] @
              indent (introductions @ assertion ("thus " ^ fact) proved) @ ["end;"] in
          lines,l in
        let join roles kids =
          let parts,names=List.split(List.map2 sub roles kids) in
          List.concat parts,By(cite s ((if cites_context s then refs else [])@names)) in
        let cases context arms =
          let branch (p,prove) =
            let lab=label "case_hyp" in
            let lines,last=prove ((p,lab)::context) in
            ["suppose " ^ claim p ^ " [" ^ lab ^ "];"] @ indent lines @ [finish last] in
          "cases;" :: List.concat_map branch arms,End in
        (* A single tactical can perform several case splits. Recover the
           successive binary decisions from the hypotheses on its leaves. *)
        let multiple_cases () =
          (* If every leaf below a decision used the same routine rewrite,
             check whether that rewrite already closes the parent. Quote only
             the assumptions available before making the decision. *)
          let shared_rewrite asl = function
            | (Prooftree(_,(s,tac),[]),_)::others
                when routine_rewrite s && List.for_all (function
                  | Prooftree(_,(other,_),[]),_ -> other=s | _ -> false) others &&
                  closes_by tac (asl,w) -> Some(s,tac)
            | _ -> None in
          let rec split context asl = function
            | [child,[]] -> body context child
            | (_,first)::_ as rows ->
                (match shared_rewrite asl rows with
                 | Some(s,tac) -> [],By(cite s (leaf_labels s tac (asl,w) context))
                 | None ->
                let has p facts=List.exists (aconv p) facts in
                let opposite p=if is_neg p then dest_neg p else mk_neg p in
                let covers p=List.for_all (fun (_,facts) ->
                  has p facts <> has (opposite p) facts) rows in
                let p=List.find covers first in
                let arm q =
                  let subset=List.filter_map (fun (t,facts) -> if has q facts then
                    Some(t,List.filter (fun v -> not(aconv q v)) facts) else None) rows in
                  if subset=[] then unsupported ();
                  q,(fun inner -> split inner (("",ASSUME q)::asl) subset) in
                cases context [arm p;arm (opposite p)])
            | [] -> unsupported () in
          let row child =
            let cg=goal child in
            if not(aconv w (snd cg)) || difference asm (assumptions cg)<>[] then unsupported ();
            child,difference (assumptions cg) asm in
          split context (fst g) (List.map row children) in
        match children with
        | [] -> [],By(cite s (leaf_labels s tactic g context))
        | [child] ->
          let cg=goal child in
          let introduction=try Some(introduced g cg) with Failure _ -> None in
          (match introduction with
           | Some(_::_ as sequence) ->
               let lines,inner=intros context sequence in
               let rest,last=body inner child in lines @ rest,last
           | _ ->
             (* MP_TAC followed by ANTS_TAC instantiates an existing
                implication and asks for its premise. Expose both facts in
                forward order when the original assumption matches it. *)
             let forward () =
               let fact,original=dest_imp(snd cg) in
               if not(aconv w original && same asm (assumptions cg)) then unsupported ();
               let premise,consequence=dest_imp fact in
               let cited=tryfind (fun (t,l) ->
                 let _,gs,_=MATCH_ACCEPT_TAC (ASSUME t) ([],fact) in
                 if gs=[] then l else unsupported ()) context in
               match child with
               | Prooftree(_,_,[cond;use]) when aconv (snd(goal cond)) premise &&
                   aconv (snd(goal use)) (mk_imp(consequence,w)) &&
                   same asm (assumptions(goal cond)) && same asm (assumptions(goal use)) ->
                   let instance=label "instance" and obtained=label "obtained" in
                   let lines,condition=sub "condition" cond in
                   let facts=[claim fact ^ " [" ^ instance ^ "] by MATCH_ACCEPT_TAC, " ^ cited ^ ";"] @
                     lines @ [claim consequence ^ " [" ^ obtained ^ "] by MATCH_MP_TAC, " ^
                       instance ^ ", " ^ condition ^ ";"] in
                   (match use with
                    | Prooftree(_,_,[after]) when aconv (snd(goal after)) w &&
                        same (consequence::asm) (assumptions(goal after)) ->
                        let rest,last=body ((consequence,obtained)::context) after in facts@rest,last
                    | _ ->
                        let rest,apply=sub "conclude" use in
                        facts@rest,By("MATCH_MP_TAC, " ^ apply ^ ", " ^ obtained))
               | _ -> unsupported () in
             match (try Some(forward ()) with Failure _ | Not_found -> None) with
             | Some result -> result
             | None ->
             let choices=try Some(consider context g cg) with Failure _ -> None in
             match choices with Some(lines,inner) ->
               let rest,last=body inner child in lines @ rest,last
             | None ->
             if is_exists w && same asm (assumptions cg) && can (witness g) cg then
               let rest,last=body context child in ("take " ^ claim(witness g cg) ^ ";")::rest,last
             else if aconv w (snd cg) && same asm (assumptions cg) then body context child
             else if same asm (assumptions cg) && same (miz3_goal_frees g) (miz3_goal_frees cg) then
               (match child with
                | Prooftree(_, (next,_),[]) when String.length s+String.length next<130 &&
                    not(String.starts_with ~prefix:"MATCH_MP_TAC " s) ->
                    [],By(cite ("(" ^ s ^ " THEN " ^ next ^ ")") refs)
                | _ -> join ["sufficient"] children)
             else join ["sufficient"] children)
        | [a;b] ->
          let ga=goal a and gb=goal b in
          let wa=snd ga and wb=snd gb in
          let aa=difference (assumptions ga) asm and ab=difference (assumptions gb) asm in
          if is_conj w && aconv (lhand w) wa && aconv (rand w) wb &&
              same asm (assumptions ga) && same asm (assumptions gb) then
            assertion ("thus " ^ claim wa) (body context a) @
            assertion ("thus " ^ claim wb) (body context b),End
          else if aconv wb w && aa=[] && List.exists (aconv wa) ab &&
              same (wa::asm) (assumptions gb) then
            let l=label "fact" in
            let rest,last=body ((wa,l)::context) b in
            assertion (claim wa ^ " [" ^ l ^ "]") (body context a) @ rest,last
          else (match aa,ab with
            | [u],[v] when aconv w wa && aconv w wb &&
                (aconv (mk_neg u) v || aconv (mk_neg v) u) ->
                cases context [u,(fun inner -> body inner a);v,(fun inner -> body inner b)]
            | _ when is_iff w && is_imp wa && is_imp wb &&
                     aconv (lhand w) (lhand wa) && aconv (rand w) (rand wa) &&
                     aconv (lhand wa) (rand wb) && aconv (rand wa) (lhand wb) ->
                join ["forward";"backward"] children
            | _ when String.ends_with ~suffix:"INDUCT_TAC" s || String.ends_with ~suffix:"_INDUCT" s ->
                join ["base";"step"] children
            | _ -> join ["first";"second"] children)
        | _ -> (try multiple_cases () with Failure _ | Not_found ->
                 join (List.map (fun _ -> "branch") children) children) in
    let g=goal tree in
    if fst g<>[] then unsupported ();
    let lines,last=body [] tree in
    let head=header(snd g) in
    let source=assertion head (lines,last) in
    let params=List.concat_map (fun vs ->
      ["parameter " ^ String.concat " " (List.map name vs) ^ " be " ^
       string_of_type(type_of(List.hd vs)) ^ ";"]) (miz3_group_vars(frees(snd g))) in
    String.concat "\n" (params@source) ^ "\n"
  let generate tree = render None tree

  let presentation = function
    | Prooftree(_,_,[]) -> "readable-direct"
    | _ -> "readable-structured"

  let checked check_reader generate tree =
    let phase=ref "render" in
    let goal=snd(goal_of_prooftree tree) in
    let inspect text =
      let old_by= !by_item_cache and old_just= !just_cache and old_horizon= !horizon
      and old_timeout= !timeout in
      Fun.protect ~finally:(fun () -> by_item_cache:=old_by; just_cache:=old_just;
        horizon:=old_horizon; timeout:=old_timeout) (fun () ->
        by_item_cache:=undefined; just_cache:=undefined; horizon:=0;
        (* A speculative presentation must leave time for the original replay.
           Quit at the first unproved step. The ordinary editor and disk reader
           retain their normal timeout and error reporting. *)
        timeout:=max 1 (min 4 old_timeout);
        let parsed=parse_proof text in
        match List.rev parsed with
        | ((_,_,Have (header,_,_)) as step)::params when aconv header goal &&
            List.for_all (function _,_,Parameter _ -> true | _ -> false) params ->
            let _,errors,th=miz3_check_proof false parsed in
            let a,b,c=errors in
            if errors<>(0,0,0) then failwith (Printf.sprintf "Miz3 errors %d,%d,%d" a b c);
            if hyp th<>[] || not(aconv (concl th) goal) then failwith "different sequent";
            step
        | _ -> unsupported ()) in
    try let text=generate tree in
        phase:="source read-back";
        let step=inspect text in
        phase:="reader read-back";
        check_reader (fun () -> ignore(inspect text));
        Ok step
    with (Failure _ | Noparse | Timeout | Not_found | Mizar_error _) as ex ->
      Result.Error (!phase ^ ": " ^ Printexc.to_string ex)
end;;

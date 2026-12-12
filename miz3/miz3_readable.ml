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
  (* Reprint the claims of an archived proof in the same lexical scope.
     Each shorter claim must parse as the same typed HOL term. The caller
     checks the complete result before replacing the saved proof. *)
  let compact_proof text =
    let claim_scope = function
      | Have (tm,_,_) | Assume (tm,_) | Thus (tm,_,_) | Take tm | Suppose (tm,_) -> Some tm
      | _ -> None in
    let compact_claim scope substep = function
      | [head; claim; labels; reason; ending] as original ->
          (match claim_scope substep with
           | None -> original
           | Some tm ->
               let before,body,after = strings_of_toks claim in
               let indent = match String.rindex_opt before '\n' with
                 | Some last -> String.length before - last - 1
                 | None -> 0 in
               let printed = miz3_compact_term_in_scope scope (String.make indent ' ') 0 tm in
               let printed = if String.ends_with ~suffix:"]" printed then "(" ^ printed ^ ")" else printed in
               if String.length printed >= String.length body then original else
                 let tokens=lex2 (before ^ printed ^ after) in
                 let error,again=term_of_hol (type_of tm=bool_ty) scope tokens in
                 if error=0 && aconv tm again then [head;tokens;labels;reason;ending] else original)
      | original -> original in
    let rec steps scope = function
      | [] -> []
      | step::rest ->
          let compact,scope'=one scope step in
          compact :: steps scope' rest
    and one scope (status,source,substep) =
      let source'=compact_claim scope substep source in
      let substep',scope'=match substep with
        | Have(tm,labels,proof) -> Have(tm,labels,just scope proof),scope
        | Thus(tm,labels,proof) -> Thus(tm,labels,just scope proof),scope
        | Now(labels,proof) -> Now(labels,just scope proof),scope
        | Qed(proof) -> Qed(just scope proof),scope
        | Consider(vars,tm,labels,proof) -> Consider(vars,tm,labels,just scope proof),List.rev_append vars scope
        | Cases(proof,branches) -> Cases(just scope proof,List.map (just scope) branches),scope
        | Let vars -> substep,List.rev_append vars scope
        | Parameter vars -> substep,vars@scope
        | Set(tm,_) -> substep,fst(dest_eq tm)::scope
        | _ -> substep,scope in
      (status,source',substep'),scope'
    and just scope = function
      | Proof(first,body,last) ->
          let edge=Option.map (fun step -> fst(one scope step)) in
          Proof(edge first,steps scope body,edge last)
      | original -> original in
    let proof = parse_proof text in
    if List.exists (fun (status,_) -> status>0) (src_of_steps proof) then
      failwith "proof compaction requires a parsed proof";
    string_of_src 0 (src_of_steps (steps [] proof))

  let header tm =
    let tm=miz3_printable_term tm in
    let vs,body=strip_forall tm in
    if vs=[] then claim body else
    let body_text=print body in
    let with_types kept =
      let variable v=if mem v kept then "(" ^ binder v ^ ")" else name v in
      "!" ^ String.concat " " (List.map variable vs) ^ ". (" ^ body_text ^ ")" in
    let typed=with_types vs and inferred=claim tm in
    let shorter a b=if String.length a<String.length b then a else b in
    let ordinary=shorter inferred typed in
    if not(String.contains ordinary ':') || List.length vs>12 then ordinary else
    (* One typed binder often fixes the types of several sets, functions or
       elements. Remove a binder annotation only when both grammars still
       recover the full original statement, including its type variables. *)
    let accepts text =
      let parse () = try let err,t=term_of_hol false (frees tm) (lex2 text) in
        err=0 && aconv tm t with Failure _ | Noparse -> false in
      parse () && (match !miz3_second_parse with None -> true | Some also -> also parse) in
    let plain=with_types [] in
    if accepts plain then shorter plain ordinary else
    let _,best=List.fold_left (fun (kept,best) v ->
      let rest=List.filter ((<>) v) kept in
      let candidate=with_types rest in
      if accepts candidate then rest,shorter candidate best else kept,best)
      (vs,ordinary) (List.rev vs) in best
  let let_groups groups = List.map (fun vs ->
    "let " ^ String.concat " " (List.map miz3_declaration_name vs) ^ " be " ^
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
  let tactic_named name source =
    let n=String.length name in
    String.starts_with ~prefix:name source &&
    (String.length source=n || List.mem source.[n] [' ';'\n';'\t';'\r'])
  let cites_context s =
    not(List.exists (fun name -> tactic_named name s)
      ["MATCH_MP_TAC";"EQ_TAC";"CONJ_TAC";"AP_TERM_TAC";"INDUCT_TAC";"LIST_INDUCT_TAC";
       "REWRITE_TAC";"ONCE_REWRITE_TAC";"PURE_REWRITE_TAC";"PURE_ONCE_REWRITE_TAC"])
  let routine_rewrite s = List.exists (fun name -> tactic_named name s)
    ["ASM_REWRITE_TAC";"REWRITE_TAC";"ONCE_REWRITE_TAC";"PURE_REWRITE_TAC";
     "PURE_ONCE_REWRITE_TAC";"ASM_SIMP_TAC";"SIMP_TAC"]
  let closes_by tac goal =
    try let _,gs,_=(TIMED_TAC 1 (tac THEN NO_TAC)) goal in gs=[]
    with Failure _ | Timeout -> false
  let conditional_arm parent decision child =
    let yes=if is_neg decision then EQF_INTRO(ASSUME decision) else EQT_INTRO(ASSUME decision) in
    (* Reduce the same Boolean choice on both terms. Using an arbitrary
       child equality as a rewrite rule can expand its own left side. *)
    let reduce=PURE_REWRITE_CONV [yes;COND_CLAUSES] in
    try aconv (rand(concl(reduce parent))) (rand(concl(reduce child)))
    with Failure _ -> false
  let leaf_labels s tac (asl,w) context =
    let original=List.rev asl in
    let closes rows=closes_by tac (List.rev rows,w) in
    let shrink=routine_rewrite s || List.mem s ["ASM_ARITH_TAC";"ASM_REAL_ARITH_TAC";"ASM_INT_ARITH_TAC"] in
    let kept=if not shrink || original=[] then original else if closes [] then []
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
  let intermediate groups head (lines,last as proved) =
    let ordinary line = match lex2 line with
      | (_,Resword w,_)::_ when mem w mizar_words -> false
      | _ -> true in
    let flat_fact line = ordinary line &&
      List.exists (function _,Resword "by",_ -> true | _ -> false) (lex2 line) &&
      String.ends_with ~suffix:";" line in
    (* A rendered Have or Now subproof owns its indented lines and its
       closing step. Moving the complete lemma preserves its binders.
       Introductions and thesis-directed steps at this level stay put. *)
    let rec closed = function
      | [] -> true
      | line::rest when flat_fact line -> closed rest
      | line::"proof"::rest when ordinary line && String.ends_with ~suffix:"]" line ->
          close_block rest
      | line::rest when String.starts_with ~prefix:"now [" line &&
                        String.ends_with ~suffix:"]" line -> close_block rest
      | _ -> false
    and close_block = function
      | line::rest when String.starts_with ~prefix:"  " line -> close_block rest
      | line::rest when line="end;" || String.starts_with ~prefix:"qed by " line -> closed rest
      | _ -> false in
    let lift just=lines @ [head ^ " by " ^ just ^ ";"] in
    match last,groups with
    | By just,_ when List.for_all flat_fact lines -> lift just
    | By just,Some used when closed lines -> used:=true;lift just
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

  (* STRIP_TAC can introduce a shared premise and split the thesis in the
     same refinement. When both branches are already among the assumptions,
     one citation to those premises proves the conjunction. *)
  let introduced_conjuncts parent children = match children with
    | [left;right] ->
        let a=goal_of_prooftree left and b=goal_of_prooftree right in
        let facts=assumptions a in
        if not(same facts (assumptions b) && List.exists (aconv (snd a)) facts &&
               List.exists (aconv (snd b)) facts && List.for_all miz3_closed_prooftree children) then None else
        (try match introduced parent (fst a,mk_conj(snd a,snd b)) with
         | [] -> None
         | sequence -> Some(sequence,[snd a;snd b])
         with Failure _ -> None)
    | _ -> None

  let witness g child =
    let v,b=dest_exists(snd g) in
    let _,inst,_=term_match [] b (snd child) in
    let t=rev_assoc v inst in
    if not(aconv (vsubst [t,v] b) (snd child)) then unsupported (); t

  (* A general rewrite can hit a different occurrence from the source
     specialization. Keep its shorter spelling only for identical HOL goals
     and identical labelled assumptions on every branch. *)
  let checked_rewrite rewrite_names g children ((source,_) as original) =
    if not(routine_rewrite source && String.contains source '(') then original else
    match rewrite_names source with
    | Some code when String.length code<String.length source ->
        (try let tac=exec_tactic code in
             let _,goals,_=TIMED_TAC 1 tac g in
             let equal_goal (asl,w) (asl',w')=aconv w w' && asl=asl' in
             if List.length goals=List.length children &&
                List.for_all2 equal_goal goals (List.map goal_of_prooftree children)
             then code,tac else original
         with Failure _ | Noparse | Timeout -> original)
    | _ -> original

  let render ?(closed_groups=Some(ref false)) ?(implicit_sets=Some(ref false)) ?(forward_facts=Some(ref false)) ?(named_instance=(fun _ -> None))
      ?(assumption_rule=(fun _ -> None)) ?(rewrite_names=(fun _ -> None)) ?(combined_rewrite=(fun _ _ -> None))
      ?(format_tactic=Fun.id) ?(premise_rule=(fun _ -> None)) ?(literal_premise=(fun _ -> None))
      ?(cited_fact_rule=(fun _ _ -> None)) share_premise tree =
    let cite tactic labs =
      let tactic=format_tactic tactic in match share_premise with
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
          String.concat " " (List.map miz3_declaration_name ws) ^ " such that " in
        (lines@[start ^ claim a ^ " [" ^ l ^ "] by MESON_TAC, " ^ given_label ^ ";"],
         (a,l)::c,ws@used,a::facts) in
      let lines,c,used,facts=List.fold_left choose ([premise],c,[],[]) (conjuncts given) in
      if used=[] || not(same extra_vars used && same new_facts facts) then unsupported ();
      lines,c in
    (* A source script often moves a known premise back into the goal just
       to pass it to a solver. Cite that premise at the claim it proves. *)
    let cited_discharge context tree target =
      match tree with
      | Prooftree(g,_,[Prooftree(cg,(solver,_),[])]) when is_imp(snd cg) ->
          let p,q=dest_imp(snd cg) in
          if not(aconv q (snd g) && same (p::assumptions cg) (assumptions g)) then None else
          let routine=match solver with
            | "SET_TAC []" -> Some("SET_TAC",SET_TAC)
            | "MESON_TAC []" | "ASM_MESON_TAC []" -> Some("MESON_TAC",MESON_TAC)
            | _ -> None in
          (match routine,List.find_opt (fun (t,_) -> aconv t p) context with
           | Some(name,run),Some(_,lab) when closes_by (run [ASSUME p]) ([],target) ->
               Some(cite name [lab])
           | _ -> None)
      | _ -> None in
    (* Once a known premise has been moved into the thesis, a sequence of
       rewrites often changes just that premise. Write the resulting facts
       in reading order. Test each rule on the actual preceding fact. *)
    let forward_rewrites initial first_label thesis tree =
      let rule_for source=tryfind (fun (tactic,rule) ->
          if not(tactic_named tactic source) then unsupported ();
          rule ^ String.sub source (String.length tactic) (String.length source-String.length tactic))
        ["REWRITE_TAC","REWRITE_RULE";"ONCE_REWRITE_TAC","ONCE_REWRITE_RULE";
         "PURE_REWRITE_TAC","PURE_REWRITE_RULE";"PURE_ONCE_REWRITE_TAC","PURE_ONCE_REWRITE_RULE";
         "SIMP_TAC","SIMP_RULE";"PURE_SIMP_TAC","PURE_SIMP_RULE"] in
      let rec walk count previous lab = function
        | Prooftree(g,source,children) when count<32 ->
            let p,w=dest_imp(snd g) in
            if not(aconv p previous && aconv w thesis) then unsupported ();
            let target=match children with
              | [child] -> let cg=goal child in
                  let q,w'=dest_imp(snd cg) in
                  if not(aconv w' thesis && same (assumptions cg) (assumptions g))
                  then unsupported (); q
              | [] when count>0 -> thesis
              | _ -> unsupported () in
            let code,_=checked_rewrite rewrite_names g children source in
            let rule=rule_for code in
            let tac=exec_thmtactic ("(ACCEPT_TAC o (" ^ rule ^ "))") in
            if aconv previous target || not(closes_by (tac (ASSUME previous)) ([],target))
            then unsupported ();
            let just=cite rule [lab] in
            (match children with
             | [] -> [],By just
             | [child] ->
                 let next=label "step" in
                 let tail,last=walk (count+1) target next child in
                 (claim target ^ " [" ^ next ^ "] by " ^ just ^ ";")::tail,last
             | _ -> unsupported ())
        | _ -> unsupported () in
      walk 0 initial first_label tree in
    let by_implication context fact th major_lab =
      let _,subgoals,_=MATCH_MP_TAC th ([],fact) in
      match subgoals with
      | [[],premise] ->
          let matching goal=tryfind (fun (t,l) ->
            let _,remaining,_=MATCH_ACCEPT_TAC (ASSUME t) ([],goal) in
            if remaining=[] then (t,l) else unsupported ()) context in
          (try cite "MATCH_MP_TAC" [major_lab;snd(matching premise)] with Failure _ ->
            let parts=conjuncts premise in
            if List.length parts<2 then unsupported ();
            let facts=List.map matching parts in
            let cited=th::List.map (ASSUME o fst) facts in
            if not(closes_by (MESON_TAC cited) ([],fact)) then unsupported ();
            cite "MESON_TAC" (major_lab::List.map snd facts))
      | _ -> unsupported () in
    let intermediate=intermediate closed_groups in
    let steps=ref 0 in
    let rec body context t =
      incr steps; if !steps>180 then unsupported ();
      match t with
      | Open_goal _ -> unsupported ()
      | Prooftree(g,source,children) ->
        let s,tactic=checked_rewrite rewrite_names g children source in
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
        (* A theorem rule following prove acts on the entire original fact.
           Preserve that fact even when its proof is a single tactic. *)
        match children,premise_rule s with
        | [child],Some forward ->
            let lines,lab=sub "sufficient" child in lines,By(cite forward [lab])
        | _ -> match introduced_conjuncts g children with
        | Some(sequence,parts) ->
            let lines,inner=intros context sequence in
            lines,By(cite "MESON_TAC" (setify (labels inner parts)))
        | None -> match children with
        | [] -> [],By(cite s (leaf_labels s tactic g context))
        | [child] when forward_facts<>None && tactic_named "ABBREV_TAC" s ->
            (match forward_facts with Some used -> used:=true | None -> ());
            let cg=goal child in
            let v=match difference (miz3_goal_frees cg) (miz3_goal_frees g) with
              | [v] -> v | _ -> unsupported () in
            let child_facts=assumptions cg in
            let folded=List.find (fun fact -> is_eq fact && aconv (rand fact) v &&
              not(vfree_in v (lhand fact))) child_facts in
            let rhs=lhand folded in
            if not(aconv w (vsubst [rhs,v] (snd cg))) then unsupported ();
            let def=label "definition" and fold=label "fold" in
            let implicit=match implicit_sets with Some used -> used:=true; true | None -> false in
            let set="set " ^ miz3_declaration_name v ^ " = " ^ claim rhs ^ (if implicit then ";" else " [" ^ def ^ "];") in
            let folded_fact=claim folded ^ " [" ^ fold ^ (if implicit then "] by REFL_TAC;" else "] by SYM, " ^ def ^ ";") in
            let derive (lines,inner) fact =
              if List.exists (fun (t,_) -> aconv t fact) inner then lines,inner else
              let expanded=vsubst [rhs,v] fact in
              let _,prior=List.find (fun (p,_) -> aconv expanded p) context in
              if implicit then lines,(fact,prior)::inner else
              let lab=label "given" in
              let just=claim fact ^ " [" ^ lab ^ "] by SUBS, " ^ fold ^ ", " ^ prior ^ ";" in
              lines@[just,Some lab],(fact,lab)::inner in
            let givens,inner=List.fold_left derive ([],(folded,fold)::context) child_facts in
            let lines,last=body inner child in
            let givens=used_introductions givens (lines,last) in
            let folded=used_introductions [folded_fact,Some fold] (givens@lines,last) in
            let intro=set::folded@givens in
            if aconv w (snd cg) then intro@lines,last else
            let l=label "result" in
            intro @ intermediate (claim(snd cg) ^ " [" ^ l ^ "]") (lines,last),
            By(if implicit then l else cite "SUBS" [def;l])
        | [child] when forward_facts<>None && (s="RES_TAC" || tactic_named "ASSUME_TAC" s) &&
            aconv w (snd(goal child)) && difference asm (assumptions(goal child))=[] &&
            difference (miz3_goal_frees(goal child)) (miz3_goal_frees g)=[] ->
            (* The source adds local consequences while leaving its thesis
               unchanged. Present the consequences actually cited below. *)
            Option.iter (fun used -> used:=true) forward_facts;
            let added=difference (assumptions(goal child)) asm in
            let facts=List.map (fun p -> p,label "fact") added in
            let rest,last=body (facts@context) child in
            let tokens=lex2(String.concat "\n" (finish last::rest)) in
            let needed l=List.exists (function _,Ident n,_ -> n=l | _ -> false) tokens in
            let justification fact =
              let conjunction () =
                if not(is_conj fact) then unsupported ();
                let parts=conjuncts fact in
                let labs=labels context parts in
                if not(closes_by (MESON_TAC (List.map ASSUME parts)) ([],fact)) then unsupported ();
                cite "MESON_TAC" labs in
              let instance ()=match named_instance s with
                | Some name ->
                    let th=exec_thm name in
                    if hyp th<>[] || not(closes_by (MATCH_ACCEPT_TAC th) ([],fact))
                    then unsupported ();
                    cite "MATCH_ACCEPT_TAC" [name]
                | None -> unsupported () in
              try conjunction () with Failure _ | Not_found ->
              try instance () with Failure _ | Noparse ->
              try tryfind (fun (major,lab) -> by_implication context fact (ASSUME major) lab) context with Failure _ ->
              if s="RES_TAC" then cite "(RES_TAC THEN FIRST_ASSUM ACCEPT_TAC)" refs else
              let th=snd(List.find (fun (_,th) -> aconv (concl th) fact) (fst(goal child))) in
              let required=if difference (hyp th) asm=[] then labels context (hyp th) else refs in
              cite ("MATCH_ACCEPT_TAC " ^ String.trim(String.sub s 10 (String.length s-10))) required in
            let assertions=List.filter_map (fun (fact,l) ->
              if not(needed l) then None else
              Some(claim fact ^ " [" ^ l ^ "] by " ^ justification fact ^ ";")) facts in
            assertions@rest,last
        | [child] when forward_facts<>None && aconv w (snd(goal child)) &&
            difference asm (assumptions(goal child))=[] &&
            difference (miz3_goal_frees(goal child)) (miz3_goal_frees g)=[] &&
            List.length (difference (assumptions(goal child)) asm)=1 ->
            (* Some source tactics prove a fact and add it to the context.
               Apply the same tactic to the fact, then take the assumption it
               produced. The written step must prove this sequent on replay. *)
            let fact=List.hd(difference (assumptions(goal child)) asm) in
            let l=label "fact" in
            Option.iter (fun used -> used:=true) forward_facts;
            let rest,last=body ((fact,l)::context) child in
            let proof=match literal_premise s with
              | Some (code,tac) when closes_by tac ([],fact) -> cite code []
              | _ ->
                  let original ()=cite ("(" ^ s ^ " THEN FIRST_ASSUM ACCEPT_TAC)") refs in
                  (match cited_fact_rule s fact with
                   | Some name ->
                       (try let th=exec_thm name in
                            if hyp th<>[] then unsupported ();
                            by_implication context fact th name
                        with Failure _ | Noparse | Not_found -> original ())
                   | None -> original ()) in
            used_introductions [claim fact ^ " [" ^ l ^ "] by " ^ proof ^ ";",Some l] (rest,last)
            @ rest,last
        | [child] ->
          (match cited_discharge context t w with
           | Some just -> [],By just
           | None ->
          let cg=goal child in
          (* A discharged assumption becomes precisely the premise of the
             child implication. Cite it once at modus ponens. *)
          if is_imp(snd cg) && aconv (rand(snd cg)) w &&
             same (lhand(snd cg)::assumptions cg) asm &&
             difference asm (assumptions cg)<>[] then
            let premise=snd(List.find (fun (t,_) -> aconv t (lhand(snd cg))) context) in
            (try forward_rewrites (lhand(snd cg)) premise w child with
             | Failure _ | Noparse | Not_found | Timeout ->
                 let steps,implication=sub "sufficient" child in
                 steps,By(cite "MATCH_MP_TAC" [implication;premise]))
          else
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
             (* A source tactic may remove the assumption it specializes.
                Cite the actual premise once, then use its derived fact. *)
             let from_assumption () =
               let rule=match assumption_rule s with Some rule -> rule | None -> unsupported () in
               let fact,target=dest_imp(snd cg) and remaining=assumptions cg in
               if not(aconv target w) then unsupported ();
               let apply=exec_thmtactic ("miz3_forward_rule (" ^ rule ^ ")") in
               let premise=tryfind (fun (t,lab) ->
                 if same asm (t::remaining) && closes_by (apply (ASSUME t)) ([],fact)
                 then lab else unsupported ()) context in
               let lab=label "fact" in
               let write p=claim p ^ " [" ^ lab ^ "] by " ^ cite rule [premise] ^ ";" in
               let rec solver = function
                 | Prooftree(_,("REWRITE_TAC []",_),[next]) -> solver next
                 | Prooftree(_,(s,_),[]) when s="MESON_TAC []" || s="ASM_MESON_TAC []" -> true
                 | _ -> false in
               let reduced=concl(BETA_RULE(ASSUME fact)) in
               if solver child && closes_by (MESON_TAC [ASSUME reduced]) ([],w) then
                 [write reduced],By(cite "MESON_TAC" [lab])
               else match child with
                 | Prooftree(_,_,[rest]) when aconv (snd(goal rest)) w &&
                        same (fact::remaining) (assumptions(goal rest)) ->
                     let tail,last=body ((fact,lab)::context) rest in write fact::tail,last
                 | _ ->
                     let lines,consequence=sub "sufficient" child in
                     write fact::lines,By(cite "MATCH_MP_TAC" [consequence;lab]) in
             match (try Some(from_assumption ()) with Failure _ | Noparse | Not_found | Timeout ->
                    try Some(forward ()) with Failure _ | Not_found -> None) with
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
                | Prooftree(cg,next,[]) when not(tactic_named "MATCH_MP_TAC" s) ->
                    let next,_=checked_rewrite rewrite_names cg [] next in
                    let combined=if routine_rewrite s && routine_rewrite next
                      then combined_rewrite s next else None in
                    let verified=match combined with
                      | Some code -> (try let combined_tac=exec_tactic code in
                          if closes_by combined_tac g then Some(cite code (leaf_labels code combined_tac g context))
                          else None with Noparse | Failure _ -> None)
                      | None -> None in
                    (match verified with
                     | Some just -> [],By just
                     | None when String.length s+String.length next<130 ->
                         [],By(cite ("(" ^ s ^ " THEN " ^ next ^ ")") refs)
                     | None -> join ["sufficient"] children)
                | _ -> join ["sufficient"] children)
             else join ["sufficient"] children))
        | [a;b] ->
          let ga=goal a and gb=goal b in
          let wa=snd ga and wb=snd gb in
          let aa=difference (assumptions ga) asm and ab=difference (assumptions gb) asm in
          if is_conj w && aconv (lhand w) wa && aconv (rand w) wb &&
              same asm (assumptions ga) && same asm (assumptions gb) then
            assertion ("thus " ^ claim wa) (body context a) @
            assertion ("thus " ^ claim wb) (body context b),End
          else
          (* A HOL cut can add the proved fact to the assumptions directly,
             or put it in front of the thesis for the next tactic to introduce.
             Both traces have the same continuation once the fact is in scope. *)
          let continuation = match b with
            | _ when aconv wb w && aa=[] && List.exists (aconv wa) ab &&
                     same (wa::asm) (assumptions gb) -> Some b
            | Prooftree(_,_,[rest]) when is_imp wb && aconv (lhand wb) wa &&
                aconv (rand wb) w && same asm (assumptions ga) && same asm (assumptions gb) &&
                aconv (snd(goal rest)) w && same (wa::asm) (assumptions(goal rest)) -> Some rest
            | _ -> None in
          (match continuation with
          | Some next ->
              let l=label "fact" in
              let rest,last=body ((wa,l)::context) next in
              assertion (claim wa ^ " [" ^ l ^ "]") (body context a) @ rest,last
          | None -> (match aa,ab with
            | [u],[v] when aconv w wa && aconv w wb &&
                (aconv (mk_neg u) v || aconv (mk_neg v) u) ->
                cases context [u,(fun inner -> body inner a);v,(fun inner -> body inner b)]
            | [u],[v] when (aconv (mk_neg u) v || aconv (mk_neg v) u) &&
                  same (u::asm) (assumptions ga) && same (v::asm) (assumptions gb) &&
                  conditional_arm w u wa && conditional_arm w v wb ->
                (* COND_CASES_TAC can both split the condition and simplify
                   the two conclusions. Show the decision once and prove its
                   reduced thesis within each suppose block. *)
                let arm p child inner =
                  if aconv (snd(goal child)) w then body inner child else
                  let fact=snd(goal child) and case_lab=snd(List.hd inner) in
                  let branch_goal=("",ASSUME p)::fst g,w in
                  match child,cited_discharge inner child w with
                  | _,Some just -> [],By just
                  | Prooftree(_,_,[]),_ when closes_by (REWRITE_TAC [ASSUME p]) ([],w) ->
                      [],By(cite "REWRITE_TAC" [case_lab])
                  | Prooftree(_,(next,tac),[]),_ when routine_rewrite next && closes_by tac branch_goal ->
                      [],By(cite next (leaf_labels next tac branch_goal inner))
                  | Prooftree(_, (next,tac),[]),_ when routine_rewrite next &&
                      closes_by (ASM_REWRITE_TAC [] THEN tac) branch_goal ->
                      [],By(cite ("(ASM_REWRITE_TAC [] THEN " ^ next ^ ")") (refs@[case_lab]))
                  | _ ->
                      let result=label "reduced" in
                      intermediate (claim fact ^ " [" ^ result ^ "]") (body inner child),
                      By(cite "REWRITE_TAC" [case_lab;result]) in
                cases context [u,arm u a;v,arm v b]
            | _ when is_iff w && is_imp wa && is_imp wb &&
                     aconv (lhand w) (lhand wa) && aconv (rand w) (rand wa) &&
                     aconv (lhand wa) (rand wb) && aconv (rand wa) (lhand wb) ->
                join ["forward";"backward"] children
            | _ when String.ends_with ~suffix:"INDUCT_TAC" s || String.ends_with ~suffix:"_INDUCT" s ->
                join ["base";"step"] children
            | _ -> join ["first";"second"] children))
        | _ -> (try multiple_cases () with Failure _ | Not_found ->
                 join (List.map (fun _ -> "branch") children) children) in
    let g=goal tree in
    if fst g<>[] then unsupported ();
    let lines,last=body [] tree in
    let head=header(snd g) in
    let source=assertion head (lines,last) in
    let params=List.concat_map (fun vs ->
      ["parameter " ^ String.concat " " (List.map miz3_declaration_name vs) ^ " be " ^
       string_of_type(type_of(List.hd vs)) ^ ";"]) (miz3_group_vars(frees(snd g))) in
    String.concat "\n" (params@source) ^ "\n"
  let generate tree = render None tree

  let presentation = function
    | Prooftree(_,_,[]) -> "readable-direct"
    | _ -> "readable-structured"

  (* At a positive horizon Miz3 also supplies the last fact. An ASM rewrite
     can then choose a different orientation. For an inference that actually
     failed, put its tactic in a from-clause and keep all named assumptions
     in the by-clause. Miz3 then uses precisely those hypotheses. *)
  let explicit_failed_rewrites steps =
    let changed=ref false in
    let repair (error,(leading,body,trailing)) =
      let original=0,(leading,body,trailing) in
      if error<>1 then original else
      match split_step (lex2 body) with
      | [front;claim;labels;by;semi] ->
          (match fst(parse_by (by@semi)) with
           | By(Tactic(tactic,_)::(_::_ as facts),[],false)
               when List.exists (fun name -> tactic_named name tactic)
                    ["ASM_REWRITE_TAC";"ASM_SIMP_TAC";"ASM_MESON_TAC"] &&
                    List.for_all (function Label _ -> true | _ -> false) facts ->
               let names=List.filter_map (function Label l -> Some l | _ -> None) facts in
               let _,statement,_=strings_of_toks (front@claim@labels) in
               changed:=true;
               0,(leading,statement ^ " by " ^ String.concat ", " names ^
                  " from " ^ tactic ^ ";",trailing)
           | _ -> original)
      | _ -> original in
    let result=List.map repair (src_of_steps steps) in
    if !changed then Some(string_of_src 0 result) else None

  let checked ?(step_seconds=4) check_reader generate tree =
    let phase=ref "render" in
    let goal=snd(goal_of_prooftree tree) in
    let inspect check_horizon text =
      let old_by= !by_item_cache and old_just= !just_cache and old_horizon= !horizon
      and old_timeout= !timeout in
      Fun.protect ~finally:(fun () -> by_item_cache:=old_by; just_cache:=old_just;
        horizon:=old_horizon; timeout:=old_timeout) (fun () ->
        by_item_cache:=undefined; just_cache:=undefined; horizon:=check_horizon;
        (* A speculative presentation must leave time for the original replay.
           Quit at the first unproved step. The ordinary editor and disk reader
           retain their normal timeout and error reporting. *)
        timeout:=max 1 (min step_seconds old_timeout);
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
        let step=inspect 0 text and updated=ref None in
        phase:="reader read-back";
        check_reader (fun () ->
          let actual= !horizon in
          try ignore(inspect actual text) with
          | Failure _ as ex when actual<>0 ->
              (* An incompatible grammar or a failing original justification
                 takes the normal renderer fallback. Limit the diagnostic
                 to the same speculative budget as the first read. *)
              ignore(inspect 0 text);
              let old= !timeout in
              let diagnosed=Fun.protect ~finally:(fun () -> timeout:=old) (fun () ->
                timeout:=max 1 (min step_seconds old);
                let annotated,_,_=check_proof (parse_proof text) in annotated) in
              (match explicit_failed_rewrites diagnosed with
               | None -> raise ex
               | Some repaired -> ignore(inspect actual repaired);updated:=Some repaired));
        Ok(match !updated with None -> step | Some repaired -> inspect 0 repaired)
    with (Failure _ | Noparse | Timeout | Not_found | Mizar_error _) as ex ->
      Result.Error (!phase ^ ": " ^ Printexc.to_string ex)
end;;

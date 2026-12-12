needs "miz3/miz3.ml";;

type script_step =
| Tac of string * tactic
| Par of script_step list list;;

type prooftree =
| Prooftree of goal * (string * tactic) * prooftree list
| Open_goal of goal;;

let read_script filename lemmaname =
  let rec check_semisemi l =
    match l with
    | ";"::";"::_ -> true
    | " "::l' -> check_semisemi l'
    | _ -> false in
  let file = Stdlib.open_in filename in
  let lemma_string = "let "^lemmaname^" = prove" in
  let n = String.length lemma_string in
  let rec read_script1 () =
    let s = input_line file in
    if String.length s >= n && String.sub s 0 n = lemma_string
      then (explode s)@"\n"::read_script2 () else read_script1 ()
  and read_script2 () =
    let l = explode (input_line file) in
    if check_semisemi (rev l) then l else l@"\n"::read_script2 () in
  let l = read_script1 () in
  close_in file;
  l;;

let rec tokenize l =
  match l with
  | [] -> []
  | c::l' ->
      let l1,l23 = if isalnum c then many (some isalnum) l else [c],l' in
      let l2,l3 = many (some isspace) l23 in
      (implode l1,if l2 = [] then "" else " ")::tokenize l3;;

let parse_script l =
  let rec parse_statement s l =
    match l with
    | ("`",_)::(",",_)::l' -> s,l'
    | (x,y)::l' -> parse_statement (s^x^y) l'
    | [] -> failwith "parse_statement" in
  let rec parse_tactic b n s y' l =
    match l with
    | ("\\",y)::l' when not b -> parse_tactic b n (s^y'^"\\\\") y l'
    | (x,y)::l' ->
        if n = 0 && (x = "THEN" || x = "THENL" || x = ";" || x = "]" || x = ")")
        then (Tac(s,exec_tactic s)),l else
          let n' = if x = "[" || x = "(" then n + 1 else
            if x = "]" || x = ")" then n - 1 else n in
          let x',b' =
            if x = "`" then
              if b then "(parse_term \"",(not b) else "\")",(not b)
            else x,b in
          parse_tactic b' n' (s^y'^x') y l'
    | [] -> failwith "parse_tactic" in
  let rec parse_tactics tacs l =
    let tac,l' = parse_tactic true 0 "" "" l in
    parse_tactics1 (tac::tacs) l'
  and parse_tactics1 tacs l =
    match l with
    | ("THEN",_)::l' -> parse_tactics tacs l'
    | ("THENL",_)::("[",_)::l' ->
        let tac,l'' = parse_par_tactics [] l' in
        parse_tactics1 (tac::tacs) l''
    | _ -> (rev tacs),l
  and parse_par_tactics tacss l =
    let tacs,l' = parse_tactics [] l in
    match l' with
    | (";",_)::l'' -> parse_par_tactics (tacs::tacss) l''
    | ("]",_)::l'' -> (Par (rev (tacs::tacss))),l''
    | _ -> failwith "parse_par_tactics" in
  match l with
  | ("let",_)::_::("=",_)::("prove",_)::("(",_)::("`",_)::l' ->
      let s,l'' = parse_statement "" l' in
      let tacs,l''' = parse_tactics [] l'' in
     (match l''' with
      | [")",_; ";",_; ";",_] -> parse_term s,tacs
      | _ -> failwith "parse_script")
  | _ -> failwith "parse_script";;

let read_script1 filename lemmaname =
  parse_script (tokenize (read_script filename lemmaname));;

let tactic_of_script l =
  let rec tactic_of_script1 l =
    match l with
    | [] -> ALL_TAC
    | [Tac(_,tac)] -> tac
    | (Tac(_,tac))::l' -> tactic_of_script1 l' THEN tac
    | (Par ll)::l' ->
        tactic_of_script1 l' THENL (map (tactic_of_script1 o rev) ll) in
  tactic_of_script1 (rev l);;

let run_script (tm,l) = prove(tm,tactic_of_script l);;

let prooftree_of_script g l =
  let rec prooftrees_of gltl tl =
    match gltl with
    | [] -> []
    | (gl,t)::rst ->
        let tl1,tl' = chop_list (length gl) tl in
        (t tl1)::prooftrees_of rst tl' in
  let prooftree_of_script2 t gltl =
    flat (map fst gltl),(fun tl -> t (prooftrees_of gltl tl)) in
  let rec prooftree_of_script1 g l =
    match l with
    | [] -> [g],(function [t] -> t | _ -> failwith "prooftree_of_script1")
    | (Tac(s,tac))::l' ->
        let gl,t = prooftree_of_script1 g l' in
        let gltl = map (fun g' -> let _,x,_ = tac g' in
          x,(fun tl -> Prooftree(g',(s,tac),tl))) gl in
        prooftree_of_script2 t gltl
    | (Par ll)::l' ->
        let gl,t = prooftree_of_script1 g l' in
        (* HOL's THENL ignores its branch list when the first tactic closes
           the goal. Nonempty subgoal lists still require exact arity. *)
        if gl = [] then gl,t else
        let gltl = map2 prooftree_of_script1 gl (map rev ll) in
        prooftree_of_script2 t gltl in
  let gl,t = prooftree_of_script1 g (rev l) in
  t (map (fun x -> Open_goal x) gl);;

let goal_of_prooftree t =
  match t with
  | Prooftree(g,_,_) -> g
  | Open_goal(g) -> g;;

let rec miz3_closed_prooftree = function
  | Open_goal _ -> false
  | Prooftree(_,_,children) -> List.for_all miz3_closed_prooftree children;;

let rec step_of_prooftree prefix n context t =
  let frees_of_goal = miz3_goal_frees and extra_ass = miz3_extra_assms in
  let lets prefix vars =
    map (fun vs -> step_of_substep prefix (Let vs)) (miz3_group_vars vars) in
  let rec intros scope prefix n ass =
    match ass with
    | [] -> [],n,[]
    | a::ass' ->
        let steps,n',context = intros scope prefix (n + 1) ass' in
        let lab = string_of_int n in
        (step_of_substep ~scope prefix (Assume(a,[lab]))::steps),
        n',((a,lab)::context) in
  let rec steps_of_prooftrees scope prefix n context (asl,_ as g) tl =
    match tl with
    | [] -> [],[],n,context
    | t'::tl' ->
        let (asl',w' as g') = goal_of_prooftree t' in
        let prefix' = prefix^(!proof_indent) in
        let ll =
          lets prefix' (subtract (frees_of_goal g') (frees_of_goal g)) in
        let vars = flat (map (function (_,_,Let l) -> l | _ -> []) ll) in
        let ass =
          extra_ass (map (concl o snd) asl') (map (concl o snd) asl) in
        let w'' = list_mk_forall(vars, itlist (curry mk_imp) ass w') in
        try
          let lab = assoc w'' context in
          let steps,labs,n',context' =
            steps_of_prooftrees scope prefix n context g tl' in
          steps,Label lab::labs,n',context'
        with Failure "find" ->
          if vars = [] && ass = [] then
            let steps,just,n',context' =
              steps_of_prooftree scope prefix n context t' in
            try
              let lab = assoc w'' context' in
              let steps',labs,n'',context'' =
                steps_of_prooftrees scope prefix n' context' g tl' in
              (steps@steps'),Label lab::labs,n'',context''
            with Failure "find" ->
              let lab = string_of_int n' in
              let steps',labs,n'',context'' =
                steps_of_prooftrees scope prefix (n' + 1)
                  ((w',lab)::context') g tl' in
              (steps@
               [rewrap_step (step_of_substep ~scope prefix (Have(w'',[lab],just)))]@
               steps'),Label lab::labs,n'',context''
          else
            let lab = string_of_int n in
            let inner_scope=vars@scope in
            let steps,n',context' = intros inner_scope prefix' (n + 1) ass in
            (* A tactic can remove d from its child and an induction can
               reintroduce a different d further down. Miz3's let then hides
               outer labels which use the previous variable. Reprove such
               facts in the inner scope from its own assumptions. *)
            let visible = filter (fun (claim,_) ->
              not (exists (fun v -> free_in v claim) vars)) context in
            let steps',just,n'',_ =
              steps_of_prooftree inner_scope prefix' n' (rev context'@visible) t' in
            let qed = [rewrap_step (step_of_substep prefix (Qed just))] in
            (* Keep the nested proof's scope. Flattening it can leave an
               assumption label accessible only in a preceding sibling. *)
            let steps'' = steps'@qed in
            let steps''',labs,n'''',context''' =
              (* Only the proved lemma escapes this subproof. *)
              steps_of_prooftrees scope prefix n'' ((w'',lab)::context) g tl' in
            (step_of_substep ~scope prefix
              (Have(w'',[lab],
               Proof (Some (step_of_substep prefix Bracket_proof),
                 (ll@steps@steps''), None)))::
            steps'''),Label lab::labs,n'''',context'''
  and steps_of_prooftree scope prefix n context t =
    let asl,w = goal_of_prooftree t in
    let assumption = List.find_map (fun (_,th) ->
      if aconv (concl th) w then List.assoc_opt (concl th) context else None) asl in
    match t,assumption with
    | Prooftree _,Some label when miz3_closed_prooftree t ->
        (* The visible premise already proves this branch, including when
           the source chose different names for its quantified variables. *)
        [],By([Tactic("ACCEPT_TAC",fun ths -> ACCEPT_TAC (hd ths));Label label],[],false),n,context
    | Prooftree(g,_,[child]),_ when g = goal_of_prooftree child ->
        (* The child proves the identical labelled sequent. Preserve steps
           that reorder or rename assumptions or change their hypotheses. *)
        steps_of_prooftree scope prefix n context child
    | Prooftree((_,w as g),(s,tac),tl),_ ->
        let steps,f_labs,n',context' =
          steps_of_prooftrees scope prefix n context g tl in
        let b_labs = map ((fun x -> Label x) o C assoc context o concl o snd)
          (rev (fst g)) in
        let names = rev (map fst (fst g)) in
        let args = "[" ^ String.concat "; " (map (Printf.sprintf "%S") names) ^ "]" in
        let just = if tl <> [] then
          let count = length tl in
          let code = "MIZ3_HOL_BRANCHES " ^ args ^ " " ^ string_of_int count ^ " (" ^ s ^ ")" in
          By(Tactic(code,MIZ3_HOL_BRANCHES names count tac)::(b_labs@f_labs),[],false)
        (* Even unnamed assumptions are part of the source goal. Miz3's
           default horizon can otherwise add a fact that changes ASM_REWRITE_TAC. *)
        else if names <> [] then
          By(Tactic("MIZ3_HOL_CONTEXT " ^ args ^ " (" ^ s ^ ")",
                    MIZ3_HOL_CONTEXT names tac)::b_labs,f_labs,false)
        else By(Tactic(s,K tac)::b_labs,f_labs,false) in
        (* The source tactic receives the unmodified child goal. Miz3's
           usual preprocessing contracts redexes before a justification,
           which can erase the pattern required by a source rewrite. *)
        let redex = can (find_term (fun t -> is_comb t && is_abs (rator t))) in
        let beta = miz3_has_beta () in
        let raw = redex w || exists (redex o concl o snd) (fst g) in
        let just = if beta && not raw then just else match just with
          | By(Tactic(code,run)::ls,from,b) ->
              let code = if tl=[] && names=[] then "(fun _ -> (" ^ code ^ "))" else code in
              let wrapper,apply = if beta then "MIZ3_HOL_RAW",MIZ3_HOL_RAW
                                  else "MIZ3_HOL_UNREDUCED",MIZ3_HOL_UNREDUCED in
              By(Tactic(wrapper ^ " (fun () -> " ^ code ^ ")",
                        apply (fun () -> run))::ls,from,b)
          | _ -> just in
        (* A source tactic may clear all assumptions inside a nested proof.
           A Miz3 "from" justification disables the implicit preceding fact. *)
        let just = match tl,names,context,just with
          | [],[],_::_,By([tactic],[],false) -> By([],[tactic],true)
          | _ -> just in
        steps,just,n',context'
    | Open_goal _,_ -> [],By([Hole],[],false),n,context in
  match t with
  | Prooftree((_,w as g),_,children) ->
      let scope=frees_of_goal g in
      let single () =
        match steps_of_prooftrees scope prefix n context g [t] with
        | [_,_,Have(_,_,just)],_,_,_ -> just
        | _ -> failwith "step_of_prooftree" in
      let just = if children=[] then single () else
        (* Build the nested body with its final indentation and labels once.
           A tree that collapses to a single step uses the outer layout. *)
        match steps_of_prooftrees scope (prefix^(!proof_indent)) (n + 1) context g [t] with
        | [_],_,_,_ -> single ()
        | steps,[Label lab],_,_ ->
            let body,final = match last steps with
              | _,_,Have(claim,ls,j) when claim=w && mem lab ls -> butlast steps,j
              | _,_,Have _ ->
                  (* A projection can already have been proved in the
                     middle of its combined proof. Follow the returned label. *)
                  steps,By([Tactic("ACCEPT_TAC",fun ths -> ACCEPT_TAC (hd ths));Label lab],[],false)
              | _ -> failwith "step_of_prooftree" in
            Proof(Some (step_of_substep prefix Bracket_proof),
                  body@[rewrap_step (step_of_substep prefix (Qed final))],None)
        | _ -> failwith "step_of_prooftree" in
      step_of_substep ~scope prefix (Have(w,[string_of_int n],just))
  | _ -> failwith "step_of_prooftree";;

let miz3_of_hol filename lemmaname =
  let tm,l = read_script1 filename lemmaname in
  step_of_prooftree "" 1 [] (prooftree_of_script ([],tm) l);;


(* Emit a file that the ordinary Miz3 checker can read on its own. *)
let string_of_miz3_theorem ((_,_,body) as step) =
  let vars = match body with Have(t,_,_) -> frees t
    | _ -> failwith "expected a Miz3 theorem" in
  let parameters = map (fun vs -> step_of_substep "" (Parameter vs))
                       (miz3_group_vars vars) in
  string_of_src 0 (src_of_steps (parameters @ [step]));;

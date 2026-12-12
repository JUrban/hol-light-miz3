(* Render typed Miz3 reader traces with hol2mg's native statement elaborator. *)

open Hol

let field name json = Yojson.Safe.Util.member name json
let text name json = field name json |> to_string_opt
let list name json = field name json |> to_list_opt
let term name json = field name json |> tm_of_json
let children = list "children"
let before node = term "goal" (field "before" node)
let kind = text "kind"

let rec conjuncts term more = match term with
  | App (App (Const ("/\\",_),left),right) -> conjuncts left (conjuncts right more)
  | _ -> term :: more

let rec universal_parameters = function
  | App (Const ("!",_),Lam (_,ty,body)) ->
      let parameters,body = universal_parameters body in ty :: parameters,body
  | body -> [],body

let finite_type_theorems source_type constructors induction recursion =
  (* Induction gives exhaustiveness, and arbitrary constructor results in recursion give distinctness. *)
  let predicate_cases = List.map (fun constructor -> App (Bound 0,Const (constructor,source_type))) constructors in
  let induction_matches = match induction with
    | { hyps = []; concl = App (Const ("!",_),Lam (_,predicate_type,
        App (App (Const ("==>",_),premises),App (Const ("!",_),Lam (_,ty,App (Bound 1,Bound 0)))))) } ->
        predicate_type = fun_ty source_type bool_ty && ty = source_type && conjuncts premises [] = predicate_cases
    | _ -> false in
  let recursion_matches = match recursion.hyps,universal_parameters recursion.concl with
    | [], ((result_type :: _ as parameters),App (Const ("?",_),Lam (_,fn_type,body))) ->
        let count = List.length constructors in
        let equations = List.mapi (fun i constructor ->
          Some (result_type,App (Bound 0,Const (constructor,source_type)),Bound (count - i))) constructors in
        List.length parameters = count && List.for_all ((=) result_type) parameters &&
        fn_type = fun_ty source_type result_type && List.map dest_eq (conjuncts body []) = equations
    | _ -> false in
  induction_matches && recursion_matches

let register_finite_types (reg : Registry.t) (export : Hol.export) valid_name =
  let theorem_hashes = Hashtbl.create (List.length export.theorems) in
  List.iter (fun (theorem : Hol.thm_record) -> Hashtbl.replace theorem_hashes theorem.hash theorem.seq) export.theorems;
  let register record =
    let spec = text "spec" record in
    match String.split_on_char '=' spec with
    | [name;alternatives] ->
        let name = String.trim name in
        let constructors = List.map String.trim (String.split_on_char '|' alternatives) in
        let source_type = TyApp (name,[]) in
        let carrier = "hol_" ^ name in
        let values = List.mapi (fun index constructor -> constructor,carrier ^ "_" ^ constructor,Mg.Num index) constructors in
        let known_constructor constructor =
          List.assoc_opt constructor export.constants = Some source_type &&
          Registry.find_const reg constructor source_type = None in
        let exact_inductive_type = List.assoc_opt name export.type_constructors = Some 0 &&
          (match Hashtbl.find_opt theorem_hashes (text "induction_hash" record),
                 Hashtbl.find_opt theorem_hashes (text "recursion_hash" record) with
           | Some induction,Some recursion -> finite_type_theorems source_type constructors induction recursion
           | _ -> false) in
        let distinct_constructors = List.length constructors = List.length (List.sort_uniq String.compare constructors) in
        let available_names = not (Mg.is_reserved carrier) &&
          List.for_all (fun (_,target,_) -> not (Mg.is_reserved target)) values in
        if exact_inductive_type && valid_name name && not (Hashtbl.mem reg.types name) && distinct_constructors &&
           List.for_all (fun constructor -> valid_name constructor && known_constructor constructor) constructors && available_names then begin
          Hashtbl.add reg.types name
            { t_hol = name; t_arity = 0; t_carrier = Mg.Cst carrier; t_class = "native_isomorphism";
              t_status = "auto"; t_bridge = ""; t_module = "auto"; t_notes = "finite nullary datatype" };
          List.iter (fun (constructor,target,_) ->
            let entry : Registry.const_entry = {
              c_hol = constructor; c_scheme = source_type; c_args = []; c_result = Registry.RSet;
              c_template = Mg.Cst target; c_class = "native_isomorphism"; c_status = "auto";
              c_bridge = ""; c_notes = "finite datatype constructor"; c_source = "auto"; c_override = None } in
            let entries = Option.value (Hashtbl.find_opt reg.consts constructor) ~default:[] in
            Hashtbl.replace reg.consts constructor (entries @ [entry]);
            Hashtbl.replace Mg.sig_names target ()) values;
          Hashtbl.replace Mg.sig_names carrier ();
          let definitions = List.map (fun (_,target,value) -> target,value) values in
          let declaration = name ^ " = " ^ String.concat " | " constructors in
          Some (declaration,(carrier,Mg.SetEnum (List.map snd definitions)) :: definitions)
        end else None
    | _ -> None in
  List.filter_map register export.inductive_types

let type_aliases (reg : Registry.t) (export : Hol.export) =
  let inverse outer inner domain intermediate =
    let applied = App (Const (outer,fun_ty intermediate domain),
                       App (Const (inner,fun_ty domain intermediate),Bound 0)) in
    let equation = Elab.mk_eq domain applied (Bound 0) in
    List.find_opt (fun (theorem : Hol.thm_record) ->
      (theorem.name = outer || List.mem outer theorem.aliases) &&
      match theorem.seq with
      | { hyps = []; concl = App (Const ("!",quantifier),Lam (_,ty,body)) } ->
          ty = domain && quantifier = fun_ty (fun_ty domain bool_ty) bool_ty && body = equation
      | _ -> false) export.theorems in
  let alias (name,arity) =
    let abs = "mk_" ^ name and rep = "dest_" ^ name in
    if Hashtbl.mem reg.types name || Hashtbl.mem reg.consts abs || Hashtbl.mem reg.consts rep ||
       List.exists (fun t -> t.td_name = name) export.type_definitions then None
    else match List.assoc_opt abs export.constants,List.assoc_opt rep export.constants with
      | Some (TyApp ("fun",[representation;(TyApp (target,parameters) as defined)])),Some reverse
        when target = name && List.length parameters = arity &&
             parameters = List.map (fun v -> TyVar v) (List.sort_uniq String.compare (tyvars_of_ty representation)) &&
             reverse = fun_ty defined representation ->
          (match inverse abs rep defined representation,inverse rep abs representation defined with
           | Some abs_law,Some rep_law ->
               (* The exported inverse laws cover every value of both types. *)
               let declaration = { td_name = name; td_abs = abs; td_rep = rep;
                 td_nonempty = Elab.mk_exists "r" representation (Const ("T",bool_ty));
                 td_bij = Elab.mk_conj abs_law.seq.concl rep_law.seq.concl } in
               Some (declaration,(abs_law.hash,rep_law.hash))
           | _ -> None)
      | _ -> None in
  List.filter_map alias export.type_constructors

exception Missing_step of string
let missing reason = raise (Missing_step reason)

type binding = { source : string * ty; target : string; view : Elab.view }

type state = {
  mutable ctx : Elab.ctx;
  facts : Yojson.Safe.t array;
  buffer : Buffer.t;
  mutable admissions : int;
  mutable claims : int;
  mutable structure : int;
  mutable retained : string list;
  mutable omissions : (string * string) list;
}

let emit st depth line =
  Buffer.add_string st.buffer (String.make (2 * depth) ' ');
  Buffer.add_string st.buffer line;
  Buffer.add_char st.buffer '\n'

let issue st n reason = st.omissions <- (text "path" n, reason) :: st.omissions
let munge s = String.map (function '\r' | '\n' -> ' ' | c -> c) s
let pp = Mg.to_string

let classified = function
  | Missing_step reason | Elab.Unsupported reason -> Some reason
  | Elab.Elab_error reason | Mg.Parse_error reason | Hol.Type_error reason | Hol.Decode_error reason -> Some reason
  | _ -> None

let attempt st n default run =
  let length = Buffer.length st.buffer in
  let names = st.ctx.used and claims = st.claims and structure = st.structure in
  let admissions = st.admissions and omissions = st.omissions and retained = st.retained in
  try run () with error ->
    match classified error with
    | None -> raise error
    | Some reason ->
        Buffer.truncate st.buffer length;
        st.ctx.used <- names;
        st.claims <- claims;
        st.structure <- structure;
        st.retained <- retained;
        st.admissions <- admissions;
        st.omissions <- omissions;
        issue st n reason;
        default

let binder = function Free (name,ty) -> name,ty | _ -> missing "expected a source variable"
let fresh st = Elab.fresh st.ctx

let tag st node fallback =
  match list "labels" node with
  | `String name::_ when name <> "" -> fresh st ("H" ^ name)
  | _ -> fresh st fallback

let rec rename scope = function
  | Free (name,ty) as source ->
      (match List.find_opt (fun binding -> binding.source = (name,ty)) scope with
       | None -> source
       | Some binding -> Free (binding.target,ty))
  | Lam (name,ty,body) -> Lam (name,ty,rename scope body)
  | App (f,x) -> App (rename scope f,rename scope x)
  | term -> term

let rec omit_vacuous_local_types known = function
  | App ((Const ("!",_) as quantifier),Lam (name,ty,body)) ->
      let body = omit_vacuous_local_types known body in
      (* HOL types are inhabited, so an unused universal needs no carrier in the sketch. *)
      if List.exists (fun name -> not (List.mem_assoc name known)) (Hol.tyvars_of_ty ty) &&
         not (Hol.occurs_bound 0 body) then Hol.lift (-1) 1 body
      else App (quantifier,Lam (name,ty,body))
  | App (fn,arg) -> App (omit_vacuous_local_types known fn,omit_vacuous_local_types known arg)
  | Lam (name,ty,body) -> Lam (name,ty,omit_vacuous_local_types known body)
  | term -> term

let local_type_variables st tm =
  Hol.uniq (Hol.tyvars_of_tm tm)
  |> List.filter (fun name -> not (List.mem_assoc name st.ctx.tyvar_names))

let elaborate ?(rewrite=true) st scope tm view =
  ignore (Hol.type_of [] tm);
  let tm = if List.exists (fun name -> not (List.mem_assoc name st.ctx.tyvar_names)) (Hol.tyvars_of_tm tm)
    then omit_vacuous_local_types st.ctx.tyvar_names tm else tm in
  List.iter (fun name ->
    if not (List.mem_assoc name st.ctx.tyvar_names) then
      Elab.unsupported "proof-local type variable %s has no carrier in the theorem" name)
    (Hol.uniq (Hol.tyvars_of_tm tm));
  let vars = st.ctx.vars and used = st.ctx.used in
  Fun.protect ~finally:(fun () -> st.ctx.vars <- vars; st.ctx.used <- used) (fun () ->
    st.ctx.vars <- List.map (fun b -> b.target, (snd b.source,b.view,b.target)) scope;
    let meta_scope = List.filter_map (fun b -> match b.view with
      | Elab.VMetaFun (ds,_) | Elab.VMetaPred ds -> Some (b.target,List.length ds)
      | _ -> None) scope in
    let result = Elab.elab st.ctx (rename scope tm) view in
    if rewrite then fst (Rewrite.run ~scope:meta_scope result) else result)

let proposition ?rewrite st scope tm = elaborate ?rewrite st scope tm Elab.VProp
let subst variable value = Mg.subst [variable,value]

let same_target a b =
  let open Mg in
  let rec equal depth ls rs a b =
    let eq = equal depth ls rs in
    let bind x y = equal (depth + 1) ((x,depth)::ls) ((y,depth)::rs) in
    match a,b with
    | Var x, Var y ->
        (match List.assoc_opt x ls, List.assoc_opt y rs with
        | None,None -> x = y
        | x,y -> x = y)
    | Cst x,Cst y | Meta x,Meta y -> x = y
    | Num x,Num y -> x = y
    | App (f,x),App (g,y) | Imp (f,x),Imp (g,y) -> eq f g && eq x y
    | Lam (x,t,p),Lam (y,u,q) | All (x,t,p),All (y,u,q) | Ex (x,t,p),Ex (y,u,q) ->
        t = u && bind x y p q
    | LamIn (x,l,p), LamIn (y,r,q) | AllIn (x,l,p), AllIn (y,r,q)
    | AllSub (x,l,p), AllSub (y,r,q) | ExIn (x,l,p), ExIn (y,r,q)
    | ExSub (x,l,p), ExSub (y,r,q) | Sep (x,l,p), Sep (y,r,q)
    | Repl (x,l,p), Repl (y,r,q) | SigmaIn (x,l,p), SigmaIn (y,r,q)
    | PiIn (x,l,p), PiIn (y,r,q) | FamUnion (x,l,p), FamUnion (y,r,q) -> eq l r && bind x y p q
    | ReplSep (x,l,p,t), ReplSep (y,r,q,u) -> eq l r && bind x y p q && bind x y t u
    | SetEnum xs,SetEnum ys | Tuple xs,Tuple ys -> List.length xs = List.length ys && List.for_all2 eq xs ys
    | If (p,x,y), If (q,u,v) -> eq p q && eq x u && eq y v
    | _ -> false in
  a = b || equal 0 [] [] (normalize a) (normalize b)

let admitted st depth = st.admissions <- st.admissions + 1; emit st depth "admit."

let argument_step node = List.mem (kind node) ["have"; "now"; "thus"; "consider"; "cases"; "set"; "take"]

let sources node =
  let refs = list "by" node @ list "from" node in
  let names = List.filter_map (fun item ->
    match text "name" item with "" -> None | s -> Some (munge s)) refs in
  if field "previous" node = `Bool true then "previous claim" :: names else names

let hint st depth node =
  match sources node with
  | [] -> ()
  | names ->
      let raw = String.concat ", " names in
      let trimmed = if String.length raw > 400 then String.sub raw 0 400 ^ "..." else raw in
      emit st depth ("// Miz3 uses " ^ trimmed)

let assume st depth name antecedent = emit st depth ("assume " ^ name ^ ": " ^ pp antecedent ^ ".")

let introduce st depth goal scope ((name,ty) as source) =
  let old, body, view, side = match goal with
    | Mg.AllIn (bound,carrier,body) -> bound,body,Elab.VSet carrier,Some (fun n -> Elab.mg_in n carrier)
    | Mg.AllSub (bound,carrier,body) -> bound,body,Elab.VSubset carrier,
        Some (fun n -> Mg.apps (Mg.Cst "Subq") [n; carrier])
    | Mg.All (bound,Mg.Prop,body) -> bound,body,Elab.VProp,None
    | Mg.All (bound,Mg.Set,body) -> bound,body,Elab.data_view st.ctx ty,None
    | Mg.All (bound,Mg.Arr _,body) -> bound,body,Elab.view_of_type st.ctx ty,None
    | _ -> missing ("source let " ^ name ^ " has no matching target binder") in
  let target = fresh st old in
  emit st depth ("let " ^ target ^ ".");
  let value = Mg.Var target in
  Option.iter (fun make -> assume st depth (fresh st ("H" ^ target)) (make value)) side;
  let goal = subst old value body in
  let goal = match view,goal with
    | Elab.VMetaFun _, Mg.Imp (closure,rest) ->
        assume st depth (fresh st ("H" ^ target ^ "_closure")) closure;
        rest
    | _ -> goal in
  goal,{source;target;view}::scope

let introduce_step st depth goal scope node =
  List.fold_left (fun (goal,scope) json -> introduce st depth goal scope (binder (tm_of_json json)))
    (goal,scope) (list "variables" node)

let claim st depth name prop proof =
  st.claims <- st.claims + 1;
  st.structure <- st.structure + 1;
  emit st depth ("claim " ^ name ^ ": " ^ pp prop ^ ".");
  emit st depth "{";
  proof (depth + 1);
  emit st depth "}"

let only_child node = match children node with
  | [child] -> child
  | _ -> missing "source step has no single native justification"

let witness st depth scope source goal =
  let ty = Hol.type_of [] source in
  let variable,body,view,side = match goal with
    | Mg.Ex (variable,mt,body) ->
        let view = if mt = Mg.Set then Elab.data_view st.ctx ty else Elab.view_of_type st.ctx ty in
        variable,body,view,None
    | Mg.ExIn (variable,carrier,body) ->
        variable,body,Elab.VSet carrier,Some (fun value -> Elab.mg_in value carrier)
    | Mg.ExSub (variable,carrier,body) ->
        let side value = Mg.apps (Mg.Cst "Subq") [value;carrier] in
        variable,body,Elab.VSubset carrier,Some side
    | _ -> missing "source witness goal has no target existential" in
  let value = elaborate st scope source view in
  emit st depth ("witness (" ^ pp value ^ ").");
  st.structure <- st.structure + 1;
  let next = subst variable value body in
  match side with Some test -> Elab.mg_and (test value) next | None -> next

let assumptions ?(select = fun _ -> true) st scope node =
  List.filter_map (function
    | `List [`String label; `Int index] ->
        if index < 0 || index >= Array.length st.facts then
          missing "source goal assumption has no typed fact";
        let fact = tm_of_json st.facts.(index) in
        if select fact then Some (label,proposition st scope fact) else None
    | _ -> missing "invalid source goal assumption") (list "assumptions" (field "before" node))

let scoped_goal st depth scope node name goal render =
  let premises = assumptions st scope node in
  let conditional = List.fold_right (fun (_,fact) body -> Mg.Imp (fact,body)) premises goal in
  claim st depth (fresh st name) conditional (fun depth ->
    List.iter (fun (label,fact) -> assume st depth (fresh st ("H" ^ label)) fact) premises;
    render depth;
    admitted st depth)

let rec open_exists st depth node scope proof goal = function
  | [] -> scope
  | variable :: rest ->
      let name,ty as source = binder variable in
      let side, variable_type, old, body, view = match goal with
        | Mg.ExIn (old,carrier,body) ->
            let side n = Elab.mg_in n carrier in Some side,Mg.Set,old,body,Elab.VSet carrier
        | Mg.ExSub (old,carrier,body) ->
            let side n = Mg.apps (Mg.Cst "Subq") [n;carrier] in Some side,Mg.Set,old,body,Elab.VSubset carrier
        | Mg.Ex (old,mt,body) ->
            let view = if mt = Mg.Set then Elab.data_view st.ctx ty else Elab.view_of_type st.ctx ty in
            None,mt,old,body,view
        | _ -> missing ("consider " ^ name ^ " has no matching target existential") in
      let target = fresh st name in
      let value = Mg.Var target in
      let body = subst old value body in
      (match side with
       | None -> emit st depth ("apply " ^ proof ^ ".")
       | Some test ->
           let guard = Mg.Lam (target, variable_type, test value) in
           let predicate = Mg.Lam (target, variable_type, body) in
           let use = Mg.apps (Mg.Cst "exandE_i") [guard;predicate;Mg.Var proof] in
           emit st depth ("apply (" ^ pp use ^ ")."));
      emit st depth ("let " ^ target ^ ".");
      Option.iter (fun make -> assume st depth (fresh st ("H" ^ target)) (make value)) side;
      let hyp = if rest = [] then tag st node "Hconsider" else fresh st "Hex" in
      assume st depth hyp body;
      let scope = {source;target;view} :: scope in
      open_exists st depth node scope hyp body rest

let rec render_steps st depth goal scope = function
  | [] -> goal, scope
  | node::rest when kind node = "let" ->
      attempt st node (goal,scope) (fun () ->
        let length = Buffer.length st.buffer and names = st.ctx.used in
        match (try Some (introduce_step st depth goal scope node) with Missing_step _ -> None) with
        | Some (active,scope) -> render_steps st depth active scope rest
        | None ->
            Buffer.truncate st.buffer length;
            st.ctx.used <- names;
            let original_goal = proposition ~rewrite:false st scope (before node) in
            scoped_goal st depth scope node "Hgeneralized" original_goal (fun depth ->
              let active, scope = introduce_step st depth original_goal scope node in
              ignore (render_steps st depth active scope rest));
            goal,scope)
  | node::rest when List.mem (kind node) ["assume"; "suppose"] ->
      attempt st node (goal,scope) (fun () ->
        let prop = proposition st scope (term "term" node) in
        match goal with
        | Mg.Imp (antecedent,body) when same_target prop antecedent ->
            assume st depth (tag st node "Hassumption") antecedent;
            st.structure <- st.structure + 1;
            render_steps st depth body scope rest
        | _ ->
            let active = match list "after" node with
              | [after] -> proposition st scope (term "goal" after)
              | _ -> missing "source assumption changed the goal without a single surviving branch" in
            claim st depth (fresh st "Hconditional") (Mg.Imp (prop,active)) (fun depth ->
              assume st depth (tag st node "Hassumption") prop;
              ignore (render_steps st depth active scope rest);
              admitted st depth);
            goal,scope)
  | node::rest when kind node = "take" ->
      let rendered = attempt st node None (fun () ->
        let source = term "term" node in
        let active = proposition st scope (before node) in
        let continue depth target =
          let next = witness st depth scope source target in
          st.retained <- text "path" node :: st.retained;
          render_steps st depth next scope rest in
        if same_target active goal then Some (continue depth goal)
        else begin
          scoped_goal st depth scope node "Hwitness" active (fun depth -> ignore (continue depth active));
          Some (goal,scope)
        end) in
      (match rendered with Some result -> result | None -> render_steps st depth goal scope rest)
  | node::rest ->
      let result = attempt st node (goal,scope) (fun () ->
        let result = render_step st depth goal scope (rest = []) node in
        if argument_step node then st.retained <- text "path" node :: st.retained;
        result) in
      let goal,scope = result in render_steps st depth goal scope rest

and render_just st depth goal scope node =
  if kind node = "proof" then ignore (render_steps st depth goal scope (children node))
  else hint st depth node;
  admitted st depth

and render_step st depth goal scope last node =
  let unchanged () = goal,scope in
  let next_term () = proposition st scope (term "term" node) in
  let defined_claim default prop just =
    let name = tag st node default in
    claim st depth name prop (fun depth -> render_just st depth prop scope just);
    name in
  match kind node with
  | "have" | "now" ->
      let source = term "term" node in
      let source,parameters = match local_type_variables st source with
        | [] -> source,[]
        | _ ->
            let source = omit_vacuous_local_types st.ctx.tyvar_names source in
            source,local_type_variables st source in
      let just = only_child node in
      (match parameters with
       | [] -> ignore (defined_claim "Hclaim" (proposition st scope source) just)
       | _ ->
           (* A local type parameter cannot change a surrounding term's fixed carrier. *)
           if List.exists (fun binding ->
             List.exists (fun name -> List.mem name parameters) (Hol.tyvars_of_ty (snd binding.source))) scope
           then missing "proof-local type variable is already used by an active term";
           let name = tag st node "Hclaim" in
           let outer = st.ctx and used = st.ctx.used in
           let carriers = List.map (fun variable -> variable,fresh st (Elab.sanitize_tyvar variable)) parameters in
           let nonempty name = Elab.mg_neq (Mg.Var name) (Mg.Cst "Empty") in
           st.ctx <- { outer with tyvar_names = outer.tyvar_names @ carriers };
           Fun.protect ~finally:(fun () -> st.ctx <- outer; outer.used <- used) (fun () ->
             let prop = proposition st scope source in
             let local_premise fact =
               List.exists (fun variable -> List.mem variable parameters) (Hol.tyvars_of_tm fact) in
             let premises = assumptions ~select:local_premise st scope node in
             let conditional = List.fold_right (fun (_,fact) body -> Mg.Imp (fact,body)) premises prop in
             let quantified = List.fold_right (fun (_,name) body ->
               Mg.All (name,Mg.Set,Mg.Imp (nonempty name,body))) carriers conditional in
             claim st depth name quantified (fun depth ->
               List.iter (fun (_,name) ->
                 emit st depth ("let " ^ name ^ ".");
                 assume st depth (fresh st ("H" ^ name)) (nonempty name)) carriers;
               List.iter (fun (label,fact) -> assume st depth (fresh st ("H" ^ label)) fact) premises;
               render_just st depth prop scope just)));
      unchanged ()
  | "thus" ->
      let prop = next_term () and just = only_child node in
      if last && same_target prop goal && kind just = "by" then begin
        st.claims <- st.claims + 1;
        st.structure <- st.structure + 1;
        emit st depth ("prove " ^ pp prop ^ ".");
        hint st depth just;
        unchanged ()
      end else begin
        let name = defined_claim "Hthus" prop just in
        match goal, list "after" node with
        | Mg.App (Mg.App (Mg.Cst "and", left), right), [after] when same_target left prop ->
            let aligned = try same_target right (proposition st scope (term "goal" after))
              with error when Option.is_some (classified error) -> false in
            if aligned then begin
              let apply = Mg.apps (Mg.Cst "andI") [left;right;Mg.Var name] in
              emit st depth ("apply (" ^ pp apply ^ ").");
              right,scope
            end else unchanged ()
        | _ -> unchanged ()
      end
  | "set" ->
      let ty,variable,value = match Hol.dest_eq (term "term" node) with
        | Some data -> data | None -> missing "set step is not a definition" in
      let name,_ as source = binder variable in
      let view = Elab.view_of_type st.ctx ty in
      let rhs = elaborate st scope value view in
      let target = fresh st name in
      emit st depth ("set " ^ target ^ " := " ^ pp rhs ^ ".");
      st.structure <- st.structure + 1;
      goal,{source;target;view}::scope
  | "consider" ->
      let just = only_child node in
      let existential = proposition st scope (before just) in
      let name = fresh st "Hex" in
      claim st depth name existential (fun depth -> render_just st depth existential scope just);
      goal,open_exists st depth node scope name existential (List.map tm_of_json (list "variables" node))
  | "cases" ->
      (match children node with
       | split::branches ->
           let split_prop = proposition st scope (before split) in
           ignore (defined_claim "Hcases" split_prop split);
           List.iter (fun branch -> ignore (attempt st branch () (fun () ->
             let condition = proposition st scope (before branch) in
             claim st depth (fresh st "Hcase") condition (fun depth -> render_just st depth condition scope branch)))) branches
       | [] -> missing "case split has no reader branches");
      unchanged ()
  | "qed" ->
      let just = only_child node in
      if kind just = "proof" then ignore (render_steps st depth goal scope (children just))
      else begin
        if depth > 0 then begin
          let prop = proposition st scope (before just) in
          if same_target prop goal then emit st depth ("prove " ^ pp prop ^ ".")
        end;
        hint st depth just
      end;
      unchanged ()
  | "exec" ->
      let same = match list "after" node with [after] -> term "goal" after = before node | _ -> false in
      emit st depth ("// Miz3 executes " ^ munge (text "name" node));
      if not same then issue st node "source tactic changes the proof goal";
      unchanged ()
  | "empty" | "bracket" -> unchanged ()
  | other -> missing ("unhandled source step " ^ other)

let rec observed node =
  let here = if argument_step node then 1 else 0 in
  here + List.fold_left (fun total child -> total + observed child) 0 (children node)

let direct_proof proof =
  kind proof = "by" ||
  match List.filter (fun step -> not (List.mem (kind step) ["let"; "empty"; "bracket"])) (children proof) with
  | [step] when kind step = "qed" -> kind (only_child step) = "by"
  | _ -> false

let setup st seq statement =
  let drop_carrier_binder goal (_,name) = match goal with
    | Mg.All (target,Mg.Set,body) when target = name -> emit st 0 ("let " ^ target ^ "."); body
    | _ -> missing ("target statement has no carrier binder for " ^ name) in
  let goal = List.fold_left drop_carrier_binder statement st.ctx.tyvar_names in
  let carriers = List.map (fun (_,name) -> Elab.mg_neq (Mg.Var name) (Mg.Cst "Empty")) st.ctx.tyvar_names in
  let rec nonempty goal = match goal with
    | Mg.Imp (antecedent,rest) when List.mem antecedent carriers ->
        assume st 0 (fresh st "Hnonempty") antecedent; nonempty rest
    | _ -> goal in
  let fvs = Hol.uniq (List.concat_map Hol.frees (seq.concl::seq.hyps)) in
  let goal,scope = List.fold_left (fun (goal,scope) variable ->
    introduce st 0 goal scope variable) (nonempty goal,[]) fvs in
  let source_hypothesis current hyp =
    let expected = proposition st scope hyp in
    match current with
    | Mg.Imp (antecedent,body) when same_target expected antecedent ->
        assume st 0 (fresh st "Hsource") antecedent;
        body
    | _ -> missing "open source hypothesis has no matching target premise" in
  List.fold_left source_hypothesis goal seq.hyps, scope

let write path content =
  let tmp = path ^ ".tmp" in
  let ch = open_out_bin tmp in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch content);
  Sys.rename tmp path

exception Different_source

let match_source left right =
  let invented name = String.starts_with ~prefix:"?" name in
  let rec types renames a b = match a,b with
    | TyVar x,TyVar y when invented x && invented y ->
        (match List.assoc_opt x renames with
        | Some z when z = y -> renames
        | None when not (List.exists (fun (_,z) -> z = y) renames) -> (x,y)::renames
        | _ -> raise Different_source)
    | TyVar x,TyVar y when x = y -> renames
    | TyApp (x, xs), TyApp (y, ys) when x = y && List.length xs = List.length ys ->
        List.fold_left2 types renames xs ys
    | _ -> raise Different_source in
  let rec terms renames a b = match a,b with
    | Bound x,Bound y when x = y -> renames
    | Free (x,a),Free (y,b) | Const (x,a),Const (y,b) when x = y -> types renames a b
    | Lam (_,a,p),Lam (_,b,q) -> terms (types renames a b) p q
    | App (f,x),App (g,y) -> terms (terms renames f g) x y
    | _ -> raise Different_source in
  let rec hypotheses renames left right = match left,right with
    | [],[] -> renames
    | source::rest, _ ->
        let rec choose rejected = function
          | [] -> raise Different_source
          | target::tail ->
              (try hypotheses (terms renames source target) rest (List.rev_append rejected tail)
               with Different_source -> choose (target::rejected) tail) in
        choose [] right
    | _ -> raise Different_source in
  hypotheses (terms [] left.concl right.concl) left.hyps right.hyps

let render reg references out row =
  let key = text "key" row and requested_name = text "name" row and expected = text "statement" row in
  let selector = text "selector" row in
  let trace = Yojson.Safe.from_file (text "trace" row) in
  let seq = { concl = term "concl" trace; hyps = List.map tm_of_json (list "hyps" trace) } in
  if selector <> text "selector" trace then missing "trace belongs to a different source selector";
  check_sequent seq;
  let reference = Hashtbl.find_opt references (text "reference_hash" row) in
  let signature, renames = match reference with
    | Some reference ->
        (try reference, match_source seq reference
         with Different_source -> missing "typed profile sequent differs from edition sequent")
    | None -> seq, [] in
  let result = Elab.elab_sequent reg signature in
  let regenerated = pp result.statement in
  let name,statement,comparison =
    if expected = "" then requested_name,regenerated,"new"
    else if expected = regenerated then requested_name,expected,"exact"
    else if (try same_target (Mg.parse_template regenerated) (Mg.parse_template expected) with Mg.Parse_error _ -> false) then
      requested_name,expected,"alpha_beta_equivalent"
    else match reference, text "variant_name" row with
      | Some _,variant when variant <> "" -> variant,regenerated,"fresh_variant"
      | _ -> missing ("regenerated statement differs from pinned public statement: " ^ regenerated) in
  let reference_ctx = Elab.sequent_context reg signature in
  let reverse = List.map (fun (source,target) -> target,source) renames in
  let tyvar_names = List.map (fun (var,name) -> Option.value (List.assoc_opt var reverse) ~default:var,name)
    reference_ctx.tyvar_names in
  let facts = Array.of_list (list "facts" trace) in
  let st = {ctx={reference_ctx with tyvar_names}; facts; buffer=Buffer.create 2048;
    admissions=0; claims=0; structure=0; retained=[]; omissions=[]} in
  emit st 0 ("// HOL Light " ^ selector);
  emit st 0 ("Theorem " ^ name ^ " : " ^ statement ^ ".");
  let total,direct = match list "trace" trace with
    | [] when field "statement_only" row = `Bool true -> 0,false
    | [root] ->
        let proof = only_child root in
        let total = if kind proof = "proof" then observed proof else 0 in
        let body_ok = attempt st root false (fun () ->
          if kind proof = "proof" then begin
            let goal,scope = setup st seq result.statement in
            ignore (render_steps st 0 goal scope (children proof))
          end else begin
            if seq.hyps <> [] then ignore (setup st seq result.statement);
            hint st 0 proof
          end;
          true) in
        total,(direct_proof proof && body_ok && st.omissions = [])
    | _ -> missing "expected one reader trace" in
  emit st 0 "Admitted.";
  let status =
    if st.structure > 0 then "structured"
    else if direct then "direct"
    else "header_only" in
  let file = key ^ ".mg" in
  write (Filename.concat out file) (Buffer.contents st.buffer);
  ["status",`String status; "name",`String name; "file",`String file; "statement",`String statement;
    "reference_comparison",`String comparison; "regenerated_statement",`String regenerated;
    "mapping_classes",`List (List.map (fun s -> `String s) result.classes);
    "claims",`Int st.claims; "structure",`Int st.structure; "observed",`Int total;
    "retained",`Int (List.length st.retained);
    "retained_paths",`List (List.rev_map (fun path -> `String path) st.retained);
    "local_admissions",`Int st.admissions; "theorem_admissions",`Int 1;
    "omissions",`List (List.rev_map (fun (path,reason) -> `Assoc ["path",`String path; "reason",`String reason]) st.omissions)]

let run ~with_deadline reg theorems index out =
  let refs = Hashtbl.create (List.length theorems) in
  List.iter (fun (item : Hol.thm_record) -> Hashtbl.replace refs item.hash item.seq) theorems;
  let input = open_in index in
  let output = open_out (Filename.concat out "render.jsonl") in
  Fun.protect ~finally:(fun () -> close_in input; close_out output) (fun () ->
    try while true do
      let row = Yojson.Safe.from_string (input_line input) in
      let status = try with_deadline (fun () -> render reg refs out row) with error ->
        let detail = Option.value ~default:(Printexc.to_string error) (classified error) in
        let status = match error with Elab.Unsupported _ -> "missing_mapping" | _ -> "translation_failure" in
        ["status",`String status; "diagnostic",`String detail] in
      let record = `Assoc (["key",field "key" row; "selector",field "selector" row] @ status) in
      output_string output (Yojson.Safe.to_string record ^ "\n")
    done with End_of_file -> ())

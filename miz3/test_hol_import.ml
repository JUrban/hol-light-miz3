let miz3_test_source_env = !Toploop.toplevel_env;;
let () =
  let strict = !type_invention_error in
  Fun.protect ~finally:(fun () -> type_invention_error := strict) (fun () ->
    type_invention_error := true;
    needs "miz3/miz3.ml";
    if not !type_invention_error then failwith "Miz3 changed the source's type-inference policy");;
needs "miz3/miz3_of_hol_input.ml";;
needs "miz3/miz3_source_spans.ml";;
needs "miz3/miz3_hol_recheck.ml";;
needs "miz3/miz3_binding_log.ml";;
needs "miz3/miz3_hol_history.ml";;

let miz3_numeric_ring_source = NUM_RING `!n:num. (n+1) EXP 2 = n EXP 2 + 2*n + 1`;;
let miz3_prove_numeral_reflexivity n = REFL (mk_small_numeral n);;
let miz3_fixed_numeral_fact = miz3_prove_numeral_reflexivity 3;;
let miz3_specialized_subset = ISPEC `(:num)` SUBSET_REFL;;
let miz3_test_note tm rules =
  SUBGOAL_THEN tm ASSUME_TAC THENL [MESON_TAC rules; ALL_TAC];;
let miz3_test_derive tm rules =
  SUBGOAL_THEN tm ASSUME_TAC THENL [ASM_MESON_TAC rules; ALL_TAC];;
let miz3_named_forward_rule = prove
 (`!s:real. F \/ T ==> &0 < s ==> &0 < s pow 3 /\ &0 < s`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN miz3_test_derive `&0 < s pow 3` [REAL_POW_LT] THEN
  ASM_MESON_TAC[]);;
let miz3_scoped_arithmetic_premise =
  let arithmetic = ARITH_RULE `0 < 2` in
  prove(`!p:bool. p ==> p /\ 0 < 2`,
    GEN_TAC THEN DISCH_TAC THEN miz3_test_note `0 < 2` [arithmetic] THEN ASM_MESON_TAC[]);;
let miz3_conjunction_fold = itlist (CONJ o SPEC_ALL) [ADD_SYM; MULT_SYM] TRUTH;;
let miz3_local_conjunction_fold =
  let one = TAUT `p ==> p` and two = TAUT `q ==> q` in
  itlist CONJ [one;two] TRUTH;;
let miz3_parallel_private_lemmas = prove
 (`(2+2=4) /\ (3+3=6)`,
  let left_private = prove (`2+2=4`, ARITH_TAC)
  and right_private = prove (`3+3=6`, ARITH_TAC) in
  CONJ_TAC THENL [ACCEPT_TAC left_private; ACCEPT_TAC right_private]);;
let miz3_conjunction_introduction = prove
 (`!p q:bool. p /\ q ==> q /\ p`,REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let miz3_projection_fact = TAUT `p ==> q ==> ((p /\ q) /\ (q /\ p))`;;
let miz3_composed_projection =
  (GEN_ALL o DISCH_ALL o CONJUNCT1 o UNDISCH o UNDISCH o SPEC_ALL) miz3_projection_fact;;
let miz3_arithmetic_bound = ARITH_RULE `!n:num. 5 <= n + 5`;;
let miz3_composed_bound =
  (MATCH_MP (ARITH_RULE `!n:num. 5 <= n ==> 3 <= n`) o SPEC_ALL) miz3_arithmetic_bound;;
let [miz3_normalized_left; miz3_normalized_right] =
  let pair = (`!n:num. n + 0 = n /\ 0 + n = n`, REWRITE_TAC[ADD_CLAUSES]) in
  (CONJUNCTS o REWRITE_RULE [FORALL_AND_THM] o prove) pair;;
let [miz3_project_first; miz3_project_second; miz3_project_third] = (CONJUNCTS o prove)
  (`(!n:num. n + 0 = n) /\ (!n:num. 0 + n = n) /\ (!n:num. n * 1 = n)`,
   REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]);;
let miz3_project_tuple_third,miz3_project_tuple_first =
  let ths = (CONJUNCTS o prove)
    (`(!n:num. n + 0 = n) /\ (!n:num. 0 + n = n) /\ (!n:num. n * 1 = n)`,
     REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]) in
  el 2 ths,el 0 ths;;
let miz3_vacuous_projection,miz3_ground_projection =
  (CONJ_PAIR o prove) (`(!x. T) /\ 0 = 0`, REWRITE_TAC[]);;
let miz3_undisch_proof = UNDISCH (prove (`p /\ q ==> p:bool`,MESON_TAC[]));;
let miz3_counted_calls = ref 0;;
let miz3_counted_budget = ref 0;;
let MIZ3_COUNTED_RULE tm =
  incr miz3_counted_calls; miz3_counted_budget := !timeout; TAUT tm;;
let miz3_counted_source = MIZ3_COUNTED_RULE `!p:bool. p ==> p`;;
let MIZ3_COUNTED_TAC g = incr miz3_counted_calls; REFL_TAC g;;
let miz3_counted_tactic_source = prove (`0 = 0`, MIZ3_COUNTED_TAC);;
let miz3_open_conjunction = CONJ (ASSUME `?n:num. n = 0`) TRUTH;;
let miz3_discharged_conjunction =
  let witness = prove (`?n:num. n = 0`, EXISTS_TAC `0` THEN REFL_TAC) in
  PROVE_HYP witness miz3_open_conjunction;;
new_constant("miz3_render_basis",`:num->real^N`);;
new_constant("miz3_render_span",`:(real^N->bool)->real^N->bool`);;

let test_miz3_hol_import () =
  let exact name a b =
    if not (aconv (concl a) (concl b) && hyp a = hyp b) then
      failwith ("different HOL sequent: " ^ name) in
  (* The saved child of REWRITE_TAC [INJ] predates the reader's IN rewrite. *)
  let goal = `INJ (f:A->B) (a:A->bool) (b:B->bool)` in
  let child () = match REWRITE_TAC [INJ] ([],goal) with
    | _,[(_,w)],_ -> w | _ -> failwith "expected one injection subgoal" in
  let source = child () and original = basic_rewrites () in
  let replay fact = match MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INJ]) [fact] ([],goal) with
    | _,[],justify -> justify null_inst [] | _ -> failwith "unproved injection branch" in
  let stock = replay (ASSUME source) in
  Fun.protect ~finally:(fun () -> set_basic_rewrites original) (fun () ->
    extend_basic_rewrites [IN];
    if aconv source (child ()) then failwith "unchanged reader fixture";
    exact "rewritten injection branch" stock (replay (ASSUME source));
    if can replay TRUTH then failwith "unrelated injection evidence");
  let contains text part =
    let n=String.length part in
    let rec scan i=i+n<=String.length text &&
      (String.sub text i n=part || scan(i+1)) in scan 0 in
  let prefer= !Miz3_hol_input.prefer_original_tactic and budget= !timeout in
  Fun.protect ~finally:(fun () -> Miz3_hol_input.prefer_original_tactic:=prefer; timeout:=budget) (fun () ->
    Miz3_hol_input.prefer_original_tactic:=true;
    timeout:=45;
    let original=miz3_conjunction_introduction in
    let goal=Miz3_hol_input.source_ast "`!p q:bool. p /\\ q ==> q /\\ p`" in
    let tactic=Miz3_hol_input.source_ast ("REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []" ^
      String.concat "" (List.init 360 (fun _ -> " THEN ALL_TAC"))) in
    match Miz3_hol_input.proved_sketch ~expected:(concl original) ~scope:Fun.id ~printed:Fun.id goal tactic with
    | Miz3_hol_input.Sketch("readable-direct",step) ->
        let text=string_of_miz3_theorem step in
        if String.length text <= 4096 then failwith "short original tactic fixture";
        exact "long original-tactic retry" original (thm_of_string text)
    | _ -> failwith "expected the checked original compound tactic");
  let numeric=mk_var("shadow",`:num`) and logical=mk_var("shadow",`:bool`) in
  let both=CONJ (REFL numeric) (REFL logical) in
  let tree=prooftree_of_script ([],concl both)
    [Tac("CONJ_TAC",CONJ_TAC);Par[[Tac("REFL_TAC",REFL_TAC)];[Tac("REFL_TAC",REFL_TAC)]]] in
  let text=string_of_miz3_theorem (step_of_prooftree "" 1 [] tree) in
  if not(contains text "(shadow :num)" && contains text "(shadow :bool)") then
    failwith ("missing local ascriptions for same-named variables: " ^ text);
  exact "same-named variables in fallback proof scope" both (thm_of_string text);
  let check_presentation file name markers =
    match miz3_of_hol_extended (Filename.concat !hol_dir file) name with
    | Miz3_hol_input.Sketch(method_name,step)
        when String.starts_with ~prefix:"readable-" method_name ->
        let text=string_of_miz3_theorem step in
        if not(List.for_all (contains text) markers) || contains text "MIZ3_HOL_BRANCHES"
        then failwith ("unexpected proof structure for " ^ name);
        exact name (exec_thm name) (thm_of_string text)
    | _ -> failwith ("expected a generated declarative proof for " ^ name) in
  List.iter (fun (file,name,markers) -> check_presentation file name markers)
    ["miz3/test_hol_import.ml","miz3_conjunction_introduction",["assume p /\\ q";"qed by MESON_TAC, hyp"];
     "miz3/test_hol_import.ml","miz3_discharged_conjunction",["take 0";"miz3_open_conjunction"];
     "arith.ml","ADD_SYM",["[base]";"[step]";"assume "];
     "real.ml","REAL_INV_INV",["cases;";"suppose "];
     "real.ml","REAL_INV_EQ_0",["now [forward]";"now [backward]"];
     "arith.ml","LE_ADD2",["consider ";"take "];
     "sets.ml","LIST_OF_SET_SING",["[empty]";"[singleton]";"SELECT_UNIQUE"]];
  let fixture=Filename.concat !hol_dir "miz3/test_hol_import.ml" in
  let numeral=miz3_of_hol_text fixture "miz3_fixed_numeral_fact" in
  exact "theorem rule with a literal integer" miz3_fixed_numeral_fact (thm_of_string numeral);
  let projection=miz3_of_hol_text fixture "miz3_composed_projection" in
  if not(contains projection "by MESON_TAC, miz3_projection_fact;") then
    failwith ("missing named projection premise: " ^ projection);
  exact "composed logical projection" miz3_composed_projection (thm_of_string projection);
  let bound = miz3_of_hol_text fixture "miz3_composed_bound" in
  exact "partially applied MATCH_MP in a theorem rule" miz3_composed_bound (thm_of_string bound);
  List.iteri (fun i name ->
    check_presentation "miz3/test_hol_import.ml" name
      ["ACCEPT_TAC (List.nth (CONJUNCTS th) " ^ string_of_int i ^ ")"])
    ["miz3_project_first";"miz3_project_second";"miz3_project_third"];
  List.iter (fun (name,index,original) ->
    check_presentation "miz3/test_hol_import.ml" name
      ["ACCEPT_TAC (List.nth (CONJUNCTS th) " ^ string_of_int index ^ ")"];
    exact name original (thm_of_string (miz3_of_hol_text fixture name)))
    ["miz3_project_tuple_third",2,miz3_project_tuple_third;
     "miz3_project_tuple_first",0,miz3_project_tuple_first];
  (match miz3_of_hol_extended fixture "miz3_undisch_proof" with
   | Miz3_hol_input.Sketch("UNDISCH",step) ->
       let closed=thm_of_string (string_of_miz3_theorem step) in
       exact "undischarged original premise" miz3_undisch_proof
         (Miz3_hol_recheck.restore_hypotheses 1 closed)
   | _ -> failwith "lost the original premise of UNDISCH");
  (match miz3_of_hol_extended (Filename.concat !hol_dir "arith.ml") "LT_ADD2" with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       let blocks=List.filter (function _,Resword "proof",_ -> true | _ -> false) (lex2 text) in
       if List.length blocks<>1 then failwith ("nested arithmetic reductions: " ^ text);
       exact "flat arithmetic reductions" LT_ADD2 (thm_of_string text)
   | _ -> failwith "missing arithmetic reduction proof");
  let short tm forbidden =
    let text=Miz3_readable.claim tm in
    let err,reparsed=term_of_hol false (frees tm) (lex2 text) in
    if err<>0 || not(aconv tm reparsed) || List.exists (fun bad ->
      let n=String.length bad in
      let rec scan i=i+n<=String.length text &&
        (String.sub text i n=bad || scan(i+1)) in scan 0) forbidden
    then failwith ("typed mathematical notation: " ^ text) in
  short `LENGTH ([]:A list) = 0 <=> ([]:A list) = []` ["NIL";"NUMERAL";"LENGTH:"];
  short `({}:A->bool) = {}` ["EMPTY";"((=)"];
  let arithmetic = `(&0:real) = &0` and saved= !the_interface in
  Fun.protect ~finally:(fun () -> the_interface:=saved)
    (fun () -> prioritize_int (); short arithmetic ["real_of_num";"NUMERAL"]);
  let source_syntax=Miz3_parse_scope.snapshot () in
  let old_reader= !Miz3_hol_input.reader_syntax and old_check= !Miz3_hol_input.check_reader in
  Fun.protect ~finally:(fun () ->
    Miz3_hol_input.reader_syntax:=old_reader;Miz3_hol_input.check_reader:=old_check)
    (fun () -> Miz3_parse_scope.with_syntax source_syntax (fun () ->
      prioritize_int ();
      let reader=Miz3_parse_scope.snapshot () in
      prioritize_real ();
      let goal=`(&0:real) = &0` in
      let tree=prooftree_of_script ([],goal) [Tac("REFL_TAC",REFL_TAC)] in
      Miz3_hol_input.reader_syntax:=reader;
      Miz3_hol_input.check_reader:=(fun f -> Miz3_parse_scope.with_syntax reader f);
      match Miz3_hol_input.tactic_sketch tree with
      | Miz3_hol_input.Sketch("readable-direct",step) ->
          let text=string_of_miz3_theorem step in
          let reread ()=exact "real literal in an integer reader" (REFL(lhand goal)) (thm_of_string text) in
          reread (); Miz3_parse_scope.with_syntax reader reread
      | _ -> failwith "two-grammar direct presentation"));
  Fun.protect ~finally:(fun () ->
    Miz3_hol_input.reader_syntax:=old_reader;Miz3_hol_input.check_reader:=old_check)
    (fun () -> Miz3_parse_scope.with_syntax source_syntax (fun () ->
      let goal=`SUC 2 + 1 = SUC 2 + 1` in
      let reader=Miz3_parse_scope.snapshot () in
      override_interface ("miz3_successor",`SUC`);
      Miz3_hol_input.reader_syntax:=reader;
      Miz3_hol_input.check_reader:=(fun f -> Miz3_parse_scope.with_syntax reader f);
      let tree=prooftree_of_script ([],goal) [Tac("REFL_TAC",REFL_TAC)] in
      match Miz3_hol_input.tactic_sketch tree with
      | Miz3_hol_input.Sketch("readable-direct",step) ->
          let text=string_of_miz3_theorem step in
          let tokens=List.map (function _,Ident t,_ | _,Resword t,_ -> t) (lex2 text) in
          if List.mem ":" tokens || not(List.mem "+" tokens && List.mem "SUC" tokens)
          then failwith ("explicit atoms after a removed source alias: " ^ text);
          let check ()=exact "removed source alias" (REFL(lhand goal)) (thm_of_string text) in
          check (); Miz3_parse_scope.with_syntax reader check
      | _ -> failwith "missing two-grammar notation"));
  let instance_goal=`!n:num. n+0=n /\ 0+n=n` in
  let source="ASSUME_TAC (SPEC (parse_term \"n:num\") ADD_0)" in
  let steps=[Tac("GEN_TAC",GEN_TAC);Tac(source,exec_tactic source);Tac("CONJ_TAC",CONJ_TAC);
    Par [[Tac("FIRST_ASSUM ACCEPT_TAC",FIRST_ASSUM ACCEPT_TAC)];
         [Tac("REWRITE_TAC [ADD_CLAUSES]",REWRITE_TAC [ADD_CLAUSES])]]] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],instance_goal) steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "by MATCH_ACCEPT_TAC, ADD_0;") || contains text "parse_term"
       then failwith ("explicit parameters of the uniquely matched theorem: " ^ text);
       exact "named specialization" (run_script(instance_goal,steps)) (thm_of_string text)
   | _ -> failwith "missing proof of the named specialization");
  let rewrite_goal=`!n:num. n+0=n` in
  let code="REWRITE_TAC [SPEC (parse_term \"n:num\") ADD_0]" in
  let steps=[Tac("GEN_TAC",GEN_TAC);Tac(code,exec_tactic code)] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],rewrite_goal) steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "by REWRITE_TAC [ADD_0];") then failwith ("explicit rewrite: "^text);
       exact "named rewrite" (run_script(rewrite_goal,steps)) (thm_of_string text)
   | _ -> failwith "missing proof of the named rewrite");
  let directed="ONCE_REWRITE_TAC [SPECL [parse_term \"y:num\";parse_term \"z:num\"] ADD_SYM]" in
  let original=exec_tactic directed and g=[],`x+(y+z)=k` in
  let _,remaining,_=original g in
  let selected,_=Miz3_readable.checked_rewrite Miz3_hol_input.rewrite_names g
     (List.map (fun child->Open_goal child) remaining) (directed,original) in
  if selected<>directed then failwith "an undirected commutative rewrite changed the occurrence";
  let calc_goal=`!(P:num->bool) n. P ((n+0)+0) ==> P n` in
  let src="UNDISCH_TAC (parse_term \"(P:num->bool) ((n+0)+0)\")" in
  let steps=[Tac("REPEAT GEN_TAC",REPEAT GEN_TAC);Tac("DISCH_TAC",DISCH_TAC);
    Tac(src,exec_tactic src);Tac("ONCE_REWRITE_TAC [ADD_0]",ONCE_REWRITE_TAC [ADD_0]);
    Tac("REWRITE_TAC [ADD_0]",REWRITE_TAC [ADD_0])] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],calc_goal) steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "by ONCE_REWRITE_RULE [ADD_0], hyp;" &&
              contains text "qed by REWRITE_RULE [ADD_0], step;") then failwith ("backward rewrite chain: "^text);
       exact "forward rewrite chain" (run_script(calc_goal,steps)) (thm_of_string text)
   | _ -> failwith "missing forward rewrite chain");
  let combined_goal=`!n:num. 0+(n+0)=n` in
  let steps=[Tac("GEN_TAC",GEN_TAC);Tac("REWRITE_TAC [ADD_0]",REWRITE_TAC [ADD_0]);
    Tac("REWRITE_TAC [ADD]",REWRITE_TAC [ADD])] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],combined_goal) steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "qed by REWRITE_TAC [ADD_0; ADD];") then failwith ("repeated rewrites: "^text);
       exact "one rewrite justification" (run_script(combined_goal,steps)) (thm_of_string text)
   | _ -> failwith "missing combined rewrite justification");
  let reader= !Toploop.toplevel_env in
  let local=miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml") "miz3_scoped_arithmetic_premise" in
  if not(contains local "by ARITH_TAC;") || contains local "exec_tactic" then
    failwith ("expanded the local arithmetic certificate: "^local);
  exact "a local arithmetic certificate" miz3_scoped_arithmetic_premise (thm_of_string local);
  let named=miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml") "miz3_named_forward_rule" in
  if not(contains named "by MATCH_MP_TAC, REAL_POW_LT, hyp2;") then
    failwith ("lost the named forward premise: "^named);
  exact "named forward rule" miz3_named_forward_rule (thm_of_string named);
  Fun.protect ~finally:(fun () -> Toploop.toplevel_env:=reader) (fun () ->
    Toploop.toplevel_env:=miz3_test_source_env;
    Miz3_hol_input.with_values reader (fun () ->
      let nested=exec_tactic "exec_tactic \"REFL_TAC\"" in
      if not(Miz3_readable.closes_by nested ([],`0=0`)) then
        failwith "quoted tactic could not run at its source binding";
      let tactic=exec_thmtactic "miz3_forward_rule (SPEC `n:num`)" in
      let th=ASSUME `!x:num. P x` in
      if not(Miz3_readable.closes_by (tactic th) ([],`(P:num->bool) n`))
      then failwith "forward inference in the original OCaml environment";
      let finish=exec_thmtactic "MIZ3_HOL_POST_RULE 1 (UNDISCH_ALL o PURE_REWRITE_RULE [AND_CLAUSES])" in
      let th=TAUT `p ==> p /\ T` in
      if not(Miz3_readable.closes_by (finish th) ([],`p ==> p`)) then
        failwith "theorem transformation with an original hypothesis"));
  let quote=Miz3_hol_input.quoted_tactic in
  if quote "AP_TERM (parse_term \"dest_num\")"<>"AP_TERM `dest_num`" ||
     quote "SPECL [parse_term \"x:num\"; parse_term \"y:num\"]"<>"SPECL [`x:num`; `y:num`]" ||
     quote "failwith \"parse_term t\"" <> "failwith \"parse_term t\""
  then failwith "lossless HOL term quotations in justifications";
  let specialization="POP_ASSUM (MP_TAC o SPEC (parse_term \"a:A\"))" in
  let specialized_goal=`!(P:A->bool) a. (!x. P x) ==> P a /\ P a` in
  let source_steps=[Tac("REPEAT GEN_TAC",REPEAT GEN_TAC);Tac("DISCH_TAC",DISCH_TAC);
                    Tac(specialization,exec_tactic specialization);Tac("MESON_TAC []",MESON_TAC [])] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],specialized_goal) source_steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "by SPEC `a:A`, hyp;" && contains text "qed by MESON_TAC, fact;")
       then failwith ("expected a forward specialization of the cited assumption: " ^ text);
       exact "forward specialization" (run_script(specialized_goal,source_steps)) (thm_of_string text)
   | _ -> failwith "missing forward specialization");
  if Miz3_hol_input.assumption_rule "FIRST_ASSUM (fun th -> MP_TAC (CONJ th th))" <> None
  then failwith "unrecognized assumption inference";
  let resolution_goal=`!(p:bool) q. p ==> (p ==> q) ==> q /\ p` in
  let derive="ASSUME_TAC\n  (MP (ASSUME (parse_term \"p ==> q\")) (ASSUME (parse_term \"p:bool\")))" in
  let resolution_steps=[Tac("REPEAT GEN_TAC",REPEAT GEN_TAC);Tac("DISCH_TAC",DISCH_TAC);
    Tac("DISCH_TAC",DISCH_TAC);Tac(derive,exec_tactic derive);
    Tac("ASM_REWRITE_TAC []",ASM_REWRITE_TAC [])] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],resolution_goal) resolution_steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "q [fact] by MATCH_MP_TAC, hyp2, hyp;")
       then failwith ("missing forward use of the local implication: " ^ text);
       exact "local implication as a forward fact" (run_script(resolution_goal,resolution_steps)) (thm_of_string text)
   | _ -> failwith "missing forward inference");
  let recursion_var=mk_var("SUC",`:bool->bool`) and x=mk_var("x",bool_ty) in
  let collision=mk_forall(recursion_var,mk_forall(x,mk_imp(x,mk_comb(recursion_var,x)))) in
  let check_collision text = let result,tm=term_of_hol true [] (lex2 text) in
    if result<>0 || not(aconv tm collision) then failwith ("typed recursion binder: " ^ text) in
  let renamed=miz3_printable_term ~avoid_constants:true collision in
  check_collision (Format.asprintf "%a" miz3_explicit_term renamed);
  check_collision (String.trim(string_of_term1 "" 0 collision));
  let union_goal=`!x:A. !s t:A->bool. x IN s UNION t <=> x IN s \/ x IN t` in
  let union_header=Miz3_readable.header union_goal in
  let annotations=List.filter (function _,Resword ":",_ -> true | _ -> false) (lex2 union_header) in
  if List.length annotations<>1 || not(aconv union_goal (parse_term union_header))
  then failwith ("polymorphic binder annotations: " ^ union_header);
  let typed_proof = {miz|
    !(x:num). (x:num) = (x:num)
    proof
      let x be num;
      (x:num) = (x:num) [reflexive] by REFL_TAC;
      thus thesis by ACCEPT_TAC, reflexive;
    qed;
  |miz} in
  let compact_proof = Miz3_readable.compact_proof typed_proof in
  if String.length compact_proof >= String.length typed_proof ||
     not(contains compact_proof "x = x [reflexive] by REFL_TAC;")
  then failwith ("archived proof did not compact in its original scope: " ^ compact_proof);
  exact "compacted archived proof" (thm_of_string typed_proof) (thm_of_string compact_proof);
  check_presentation "sets.ml" "INSERT_UNION" ["suppose ";"by SET_TAC, case_hyp"];
  let conditional=`(if p then SUC n else SUC m) = SUC (if p then n else m)` in
  let conditional_steps=[Tac("COND_CASES_TAC",COND_CASES_TAC);Tac("ASM_REWRITE_TAC []",ASM_REWRITE_TAC [])] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],conditional) conditional_steps) with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(List.exists (function _,Resword "suppose",_ -> true | _ -> false) (lex2 text))
       then failwith ("missing the two conditional arms: " ^ text);
       exact "conditional simplified in each arm" (run_script(conditional,conditional_steps)) (thm_of_string text)
   | _ -> failwith "missing declarative conditional branches");
  let four_cases=`(p:bool) /\ q <=> q /\ p` in
  let split_text="MAP_EVERY ASM_CASES_TAC [`p:bool`; `q:bool`]" in
  let check_decisions code expected =
    let script=[Tac(split_text,MAP_EVERY ASM_CASES_TAC [`p:bool`;`q:bool`]);
                Tac(code,exec_tactic code)] in
    match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],four_cases) script) with
    | Miz3_hol_input.Sketch("readable-structured",step) ->
        let text=string_of_miz3_theorem step in
        let decisions=List.filter (function _,Resword "cases",_ -> true | _ -> false) (lex2 text) in
        if List.length decisions<>expected then failwith ("nested case splits: " ^ text);
        exact "case decisions" (run_script(four_cases,script)) (thm_of_string text)
    | _ -> failwith "missing nested case proof" in
  check_decisions "ASM_REWRITE_TAC []" 1;
  check_decisions "(fun ((asl,_) as g) -> if List.length asl=2 then ASM_REWRITE_TAC [] g else NO_TAC g)" 3;
  let mixed=`!(f:num->real) (a:real) (g:num->real) (b:real) (c:real).
    f 0 + a + g 1 + b + c = f 0 + a + g 1 + b + c` in
  let mixed_script=[Tac("REPEAT GEN_TAC",REPEAT GEN_TAC);Tac("REFL_TAC",REFL_TAC)] in
  (match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],mixed) mixed_script) with
    | Miz3_hol_input.Sketch("readable-structured",step) ->
        let text=string_of_miz3_theorem step in
        let groups=List.filter (function _,Resword "let",_ -> true | _ -> false) (lex2 text) in
        if List.length groups<>4 then failwith ("quantifier introduction order: " ^ text);
        exact "ordered mixed-type binders" (run_script(mixed,mixed_script)) (thm_of_string text)
    | _ -> failwith "missing ordered mixed-type introductions");
  let first_goal=Miz3_hol_input.first_goal_tree in
  let cut_goal=`!n:num. 5 <= n ==> 3 <= n` in
  let cut=Tac("SUBGOAL_THEN `4 <= n` MP_TAC",SUBGOAL_THEN `4 <= n` MP_TAC) in
  let arith=Tac("ASM_ARITH_TAC",ASM_ARITH_TAC) and intro=Tac("DISCH_TAC",DISCH_TAC) in
  let cut_tree=first_goal cut_goal [[Tac("GEN_TAC",GEN_TAC)];[intro];[cut];[arith];[intro];[arith]] in
  (match Miz3_hol_input.tactic_sketch cut_tree with
   | Miz3_hol_input.Sketch("readable-structured",step) ->
       let text=string_of_miz3_theorem step in
       if not(contains text "4 <= n [fact]") || contains text "SUBGOAL_THEN" ||
          contains text "4 <= n ==> 3 <= n" then failwith ("nested cut continuation: " ^ text);
       exact "local fact from an implication cut" (prove(cut_goal,ARITH_TAC)) (thm_of_string text)
   | _ -> failwith "missing declarative proof of a cut");
  let goal=`T /\ (1=1)` in
  let commands=[[Tac("CONJ_TAC",CONJ_TAC)];[Tac("ACCEPT_TAC TRUTH",ACCEPT_TAC TRUTH)];
    [Tac("REFL_TAC",REFL_TAC)]] in
  let tree=first_goal goal commands in
  (match Miz3_hol_input.tactic_sketch tree with
   | Miz3_hol_input.Sketch(_,step) ->
       exact "first-open-goal refinement" (CONJ TRUTH (REFL `1`))
         (thm_of_string (string_of_miz3_theorem step))
   | _ -> failwith "missing refinement proof");
  if can (first_goal goal) (butlast commands) || can (first_goal goal) (commands@[[]])
  then failwith "accepted an incomplete or overlong refinement script";
  let set = mk_var("set",`:real->bool`) in
  exact "schematic predicate named set" (REFL set)
    (thm_of_string "parameter set be real->bool; (set:real->bool) = (set:real->bool) by REFL_TAC;");
  let op = mk_var("**",`:A->A->A`) in
  exact "parenthesized operator in a Miz3 declaration" (GEN op (REFL op))
    (thm_of_string "let (**) be A->A->A; thus (**) = (**) by REFL_TAC;");
  exact "parenthesized operator in a Miz3 parameter" (REFL op)
    (thm_of_string "parameter (**) be A->A->A; (**) = (**) by REFL_TAC;");
  let keyword=mk_var("be",`:num`) in
  let declaration=string_of_substep "" (Let [keyword]) in
  if not(contains declaration "let (be) be num;") then
    failwith ("ambiguous declaration of a Miz3 keyword: " ^ declaration);
  exact "parenthesized keyword in a Miz3 declaration" (GEN keyword (REFL keyword))
    (thm_of_string (declaration ^ "thus (be) = (be) by REFL_TAC;"));
  exact "parenthesized keyword in a Miz3 parameter" (REFL keyword)
    (thm_of_string "parameter (be) be num; (be) = (be) by REFL_TAC;");
  let long_source = String.concat "" (List.init 12000 (fun _ ->
    "  let (be) be num;  :: variable declaration\n")) in
  let long_tokens = lex2 long_source in
  if List.length long_tokens <> 84000 ||
     String.concat "" (List.map (fun (before,tok,after) ->
       let word = match tok with Ident s | Resword s -> s in
       before ^ word ^ after) long_tokens) <> long_source then
    failwith "long Miz3 source lost tokens or whitespace";
  let long_tactic_literal = Printf.sprintf "%S"
    (String.concat "" (List.init 12000 (fun _ -> "A\\\"\n"))) in
  (match lex2 (long_tactic_literal ^ ";") with
   | [_,Ident text,_; _,Resword ";",_] when text = long_tactic_literal -> ()
   | _ -> failwith "long quoted Miz3 tactic lost text or its closing token");
  let ty=mk_vartype "?92037" in
  let reserved=mk_var("set",ty) in
  let both=mk_forall(reserved,mk_eq(reserved,reserved)) in
  let old=thm_of_string "!(set:?92037). (set:?92037) = (set:?92037) by REWRITE_TAC[];" in
  if hyp old<>[] || not(aconv (concl old) both) then failwith "typed reserved HOL binder";
  short both ["(=)";"set :?"];
  let swapped=`(p:bool) /\ q ==> q /\ p` in
  let compound code expected =
    let script=[Tac("STRIP_TAC",STRIP_TAC);Tac(code,exec_tactic code)] in
    match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],swapped) script) with
    | Miz3_hol_input.Sketch("readable-structured",step) ->
        let text=string_of_miz3_theorem step in
        let projected=List.exists (function _,Ident "part",_ -> true | _ -> false) (lex2 text) in
        if projected<>expected then failwith ("compound assumption presentation: " ^ text);
        exact "compound assumption" (run_script(swapped,script)) (thm_of_string text)
    | _ -> failwith "missing compound-assumption proof" in
  compound "ASM_MESON_TAC []" false;
  compound "(fun ((asl,_) as g) -> if List.length asl=2 then ASM_MESON_TAC [] g else NO_TAC g)" true;
  let literal = `T` in
  let closed = [Tac("ACCEPT_TAC TRUTH",ACCEPT_TAC TRUTH);
                Par [[Tac("NO_TAC",NO_TAC)]]] in
  let exported = string_of_miz3_theorem
    (step_of_prooftree "" 1 [] (prooftree_of_script ([],literal) closed)) in
  exact "THENL after a closed goal" (run_script (literal,closed)) (thm_of_string exported);
  let live = [Tac("CONJ_TAC",CONJ_TAC); Par [[Tac("ALL_TAC",ALL_TAC)]]] in
  if (try ignore(prooftree_of_script ([],`T /\ T`) live); true with Failure _ -> false)
  then failwith "accepted a branch-count mismatch on an open goal";
  let p = `p:bool` and q = `q:bool` in
  let cache_fact fact =
    let items = [Thm("premise",fact); Tactic("use cited fact",fun ths -> ACCEPT_TAC (hd ths))] in
    let context = map (fun tm -> "",ASSUME tm) (hyp fact) in
    let err,(_,goals,justify) = tactic_of_by false items [] true (context,p) in
    if err<>0 || goals<>[] then failwith "uncertified cache regression";
    justify null_inst [] in
  just_cache := undefined;
  let branch = ADD_ASSUM q (ASSUME p) in
  exact "cached proof with an extra branch assumption" branch (cache_fact branch);
  exact "cached proof after leaving that branch" (ASSUME p) (cache_fact (ASSUME p));
  let check (file,name) =
    let original = exec_thm name in
    let text = miz3_of_hol_text (Filename.concat !hol_dir file) name in
    exact name original (thm_of_string text);
    if name = "HAS_SIZE_CLAUSES" then begin
      let filename = Filename.temp_file "miz3-roundtrip-" ".miz" in
      Fun.protect ~finally:(fun () -> Sys.remove filename) (fun () ->
        let out = open_out_bin filename in
        Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text);
        exact name original (check_file filename);
        exact name original (check_file filename))
    end in
  List.iter check
    ["sets.ml","HAS_SIZE_CLAUSES"; "calc_rat.ml","RAT_LEMMA4";
     "wf.ml","WF_REC_INVARIANT"; "pair.ml","CHOICE_PAIRED_THM";
     "lists.ml","MAP_EQ_NIL"; "sets.ml","HAS_INF_LE";
     "real.ml","SQRT_WORKS_GEN"; "lists.ml","APPEND_ASSOC";
     "arith.ml","DIV_REFL"; "lists.ml","MAP_EQ_DEGEN";
     "sets.ml","CROSS_INTERS_INTERS"; "sets.ml","CROSS_EMPTY"];
  let rejected s = try ignore(thm_of_string s); false with Mizar_error _ -> true in
  if not (rejected "(roundtrip_p:bool) = roundtrip_p by REFL_TAC;") then
    failwith "accepted an undeclared parameter";
  if not (rejected "parameter roundtrip_p be bool; roundtrip_p by NO_TAC;") then
    failwith "accepted an unproved parameterized claim";
  if not (rejected "parameter roundtrip_p be bool; roundtrip_p by #;") then
    failwith "accepted a hole";
  exact "ordinary parameter identifier" (prove (`!parameter:bool. parameter = parameter`,REWRITE_TAC[]))
    (thm_of_string "!parameter:bool. parameter = parameter by REWRITE_TAC[];");
  let roundtrip_with name code tac statement =
    let script = [Tac(code,tac)] in
    let tree = prooftree_of_script ([],statement) script in
    let text = string_of_miz3_theorem (step_of_prooftree "" 1 [] tree) in
    exact name (prove(statement,tac)) (thm_of_string text) in
  let roundtrip name = roundtrip_with name "REWRITE_TAC[]" (REWRITE_TAC[]) in
  let numeric_f = mk_var("F",`:num`) in
  let bound = mk_forall(numeric_f,mk_eq(mk_comb(`SUC`,numeric_f),mk_comb(`SUC`,numeric_f))) in
  let previous_types = !print_types_of_subterms in
  Fun.protect ~finally:(fun () -> print_types_of_subterms := previous_types) (fun () ->
    print_types_of_subterms := 2; roundtrip "bound F with an inferred non-Boolean type" bound);
  let fixture = Filename.temp_file "miz3-type-witness-" ".ml" in
  Fun.protect ~finally:(fun () -> Sys.remove fixture) (fun () ->
    let proof="(prove (`?x:bool. x`, EXISTS_TAC `T` THEN REWRITE_TAC[]))" in
    let source="module Inner = struct\nlet tybij = new_type_definition \"site_type\" " ^
      "(\"mk_site\",\"dest_site\") " ^ proof ^ ";;\nend;;\n" in
    let oc=open_out_bin fixture in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc source);
    let local=Hashtbl.fold (fun (_,_,name) b found ->
      if Miz3_source_expression.is_local_name name then (name,b.Miz3_hol_input.rhs)::found else found)
      (Miz3_hol_input.bindings fixture) [] in
    match local with
    | [name,e] ->
        let a=e.Parsetree.pexp_loc.Location.loc_start.Lexing.pos_cnum
        and b=e.Parsetree.pexp_loc.Location.loc_end.Lexing.pos_cnum in
        if name<>"Inner.__miz3_local_" ^ string_of_int a || String.sub source a (b-a)<>proof
        then failwith "type witness lost its module or source range"
    | _ -> failwith "type definition must expose exactly its nonemptiness proof");
  let fixture = Filename.temp_file "miz3-returned-proof-" ".ml" in
  Fun.protect ~finally:(fun () -> Sys.remove fixture) (fun () ->
    let returned="prove (mk_eq (target,target), REFL_TAC)" in
    let source="let selected = let target = `0:num` in " ^ returned ^ ";;\n" ^
      "let discarded = let proof = prove (`T`, REWRITE_TAC[]) in TRUTH;;\n" in
    Miz3_hol_jobs.write fixture source;
    let bindings=Miz3_hol_input.bindings fixture in
    let occurrence name=Hashtbl.fold (fun (_,_,symbol) binding found ->
      if name=symbol then Miz3_source_spans.returned_proof binding else found) bindings None in
    match occurrence "selected",occurrence "discarded" with
    | Some(_,body),None ->
        let start,stop=Miz3_source_spans.span body in
        if String.sub source start (stop-start)<>returned then failwith "incorrect returned proof range"
    | _ -> failwith "confused the returned theorem with a discarded proof");
  List.iter (fun first_proof ->
    let locals = Filename.temp_file "miz3-local-lemmas-" ".ml" in
    Fun.protect ~finally:(fun () -> Sys.remove locals) (fun () ->
      let oc = open_out_bin locals in
      Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
        output_string oc ("let get : unit -> thm * (term -> thm) = let init = let first = " ^
          first_proof ^ " in let second = prove (`T`,ACCEPT_TAC first) in fun () -> second in " ^
          "let dynamic n = prove(n,REWRITE_TAC[]) in fun () -> init (),dynamic;;"));
      let recorded=Hashtbl.fold (fun (_,_,name) (b:Miz3_hol_input.binding) acc ->
        if String.starts_with ~prefix:"__miz3_local_" name then (name,b.local_deps)::acc else acc)
        (Miz3_hol_input.bindings locals) [] in
      match List.partition (fun (_,deps) -> deps=[]) recorded with
      | [(first,[])],[(_,[(name,site)])] when name="first" && first=Miz3_source_expression.local_name site -> ()
      | _ -> failwith ("nested local proofs lost their lexical dependency for " ^ first_proof)))
    ["prove (`T`,ACCEPT_TAC TRUTH)"; "MESON [TRUTH] `T`"];
  let transcript = Filename.temp_file "miz3-interactive-" ".ml" in
  let open_file = Filename.temp_file "miz3-open-rule-" ".ml" in
  Fun.protect ~finally:(fun () -> Sys.remove open_file) (fun () ->
    let oc = open_out_bin open_file in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      output_string oc "let result = CONJUNCT2 (CONJ (ASSUME `p:bool`) (ADD_ASSUM `q:bool` (DISCH `r:bool` (ASSUME `r:bool`))));;\n");
    let original = CONJUNCT2 (CONJ (ASSUME `p:bool`)
      (ADD_ASSUM `q:bool` (DISCH `r:bool` (ASSUME `r:bool`)))) in
    match Miz3_hol_input.import ~file:open_file ~line:1 ~column:4 ~name:"result" ~occurrence:0 ~stock:original with
    | Miz3_hol_input.Sketch("UNDISCH",step) ->
        let closed=thm_of_string (string_of_miz3_theorem step) in
        exact "two hypotheses and an implication as conclusion" original
          (Miz3_hol_recheck.restore_hypotheses 2 closed)
    | _ -> failwith "missing open-sequent rule");
  Fun.protect ~finally:(fun () -> Sys.remove transcript) (fun () ->
    let oc = open_out_bin transcript in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      output_string oc
        "g `T /\\ T`;;\ne CONJ_TAC;;\nb();;\ne CONJ_TAC;;\ne (ACCEPT_TAC TRUTH);;\ne (ACCEPT_TAC TRUTH);;\nlet closed = top_thm();;\ng `T /\\ T`;;\ne CONJ_TAC;;\nlet incomplete = top_thm();;\n");
    let stock = CONJ TRUTH TRUTH in
    let load name line = Miz3_hol_input.import ~file:transcript ~line ~column:4
      ~name ~occurrence:0 ~stock in
    (match load "closed" 7 with
     | Miz3_hol_input.Sketch(_,step) ->
         exact "interactive branching and undo" stock (thm_of_string (string_of_miz3_theorem step))
     | _ -> failwith "interactive transcript was not reconstructed");
    if can (load "incomplete") 10 then failwith "accepted an incomplete interactive proof");
  let no_assumptions =
    "(fun ((asl,_) as g) -> if asl = [] then REFL_TAC g else NO_TAC g)" in
  let cleared = [Tac("GEN_TAC",GEN_TAC); Tac("DISCH_TAC",DISCH_TAC);
                 Tac("POP_ASSUM_LIST (K ALL_TAC)",POP_ASSUM_LIST (K ALL_TAC));
                 Tac(no_assumptions,exec_tactic no_assumptions)] in
  let goal = `!a:num. a = 17 ==> a = a` in
  let tree = prooftree_of_script ([],goal) cleared in
  exact "empty source assumptions inside a nested proof" (run_script(goal,cleared))
    (thm_of_string (string_of_miz3_theorem (step_of_prooftree "" 1 [] tree)));
  let number = mk_var("same",`:num`) and prop = mk_var("same",bool_ty) in
  roundtrip "free variables sharing a spelling"
    (mk_conj(mk_eq(number,number),mk_eq(prop,prop)));
  let disjoint = mk_conj(mk_forall(prop,mk_eq(prop,prop)),prop) in
  if miz3_printable_term disjoint <> disjoint then
    failwith "renamed a binder because of a free variable outside its scope";
  let nested = mk_forall(number,mk_forall(prop,mk_conj(mk_eq(number,number),prop))) in
  if not (aconv (miz3_printable_term nested) nested) then
    failwith "same spelling in nested scopes captured a variable";
  let dyn n = mk_var("u",mk_vartype n) in
  let u = dyn "?101" and v = dyn "?202" in
  exact "reconstructed rule with a fresh invented type" (REFL v)
    (prove(mk_eq(v,v),MIZ3_HOL_RULE (REFL u)));
  let given = mk_eq(u,u) and expected = mk_eq(v,v) in
  let intermediate = DISCH given (ASSUME given) in
  let reported = DISCH expected (ASSUME expected) in
  exact "post-rule closes a hypothesis with a fresh invented type" reported
    (prove(concl reported,MIZ3_HOL_POST_RULE 1 UNDISCH intermediate));
  let named = dyn "A" in
  if can (miz3_invented_inst (mk_eq(named,named))) (mk_eq(v,v)) then
    failwith "renamed an explicitly named type variable";
  let demonstration source =
    match !Toploop.parse_use_file (Lexing.from_string source) with
    | [Parsetree.Ptop_def [{pstr_desc=Parsetree.Pstr_eval(e,_);_}]] ->
        Miz3_source_expression.proof_call e
    | _ -> false in
  if not (demonstration "time (HOL_BY []) `T`;;" &&
          demonstration "time REAL_QELIM_CONV `T`;;") ||
     demonstration "time print_endline \"finished\";;" then
    failwith "incorrect anonymous theorem-call classification";
  let inspect_initializer source classify =
    match !Toploop.parse_use_file (Lexing.from_string source) with
    | [Parsetree.Ptop_def ([{pstr_desc=Parsetree.Pstr_value(_,[value]);_}] as phrase)] ->
        classify phrase value.Parsetree.pvb_expr
    | _ -> failwith "expected a single test initializer" in
  let returns_functions source = inspect_initializer source (fun phrase expression ->
    Hashtbl.mem (Miz3_binding_log.function_results phrase) expression.Parsetree.pexp_loc) in
  let initializer_dependencies source = inspect_initializer source (fun _ expression ->
    let captured = ref [] in
    ignore(Miz3_source_expression.initial_expression_proofs
      (fun _ _ dependencies rhs -> captured := dependencies :: !captured; rhs) expression);
    !captured) in
  (match initializer_dependencies
     "let test = let witness,other = `0:num`,`1:num` in let fact = prove (`?n. n = 0`, EXISTS_TAC witness THEN REFL_TAC) in fun _ -> fact;;"
   with
   | [["witness",Miz3_source_expression.Closed_expression _]] -> ()
   | _ -> failwith "missing quoted local witness in an eager proof");
  if initializer_dependencies
     "let test = let witness = `0:num` in let witness = unavailable in let fact = prove (`?n. n = 0`, EXISTS_TAC witness THEN REFL_TAC) in fun _ -> fact;;" <> []
  then failwith "an unsupported local value shadowed a quoted witness";
  if initializer_dependencies
     "let test = let conv = GEN_REWRITE_CONV I [prove (`p <=> p`, REFL_TAC)] in fun t -> conv t;;" <> [[]]
  then failwith "missing eager proof in a rewrite conversion's rule list";
  if initializer_dependencies
     "let test = let th = (ONCE_REWRITE_RULE [prove (`p <=> p`, REFL_TAC)]) TRUTH in fun () -> th;;" <> [[]]
  then failwith "missing eager proof in a fully applied rewrite rule";
  if initializer_dependencies
     "let test = let rules = [prove (`p <=> p`, REFL_TAC)] in (REWRITE_CONV rules, REWRITE_TAC rules);;" <> [[]]
  then failwith "missing eager proof in a local list";
  if initializer_dependencies
     "let left,right = (CONJ_PAIR o prove) (`T /\\ T`, let fact = prove (`T`, REWRITE_TAC[]) in CONJ_TAC THEN ACCEPT_TAC fact);;" <> [[]]
  then failwith "missing an eager tactic initializer under a composed proof";
  (match initializer_dependencies
     "let test = let solve : tactic = fun g -> REWRITE_TAC[] g in new_specification [\"review_witness\"] (prove (`T`,solve));;"
   with
   | [["solve",Miz3_source_expression.Closed_expression _]] -> ()
   | _ -> failwith "missing closed tactic in existence witness");
  if initializer_dependencies
     "let test = let local = unavailable in let solve : tactic = fun g -> local g in new_specification [\"review_witness\"] (prove (`T`,solve));;" <> []
  then failwith "captured a tactic with an unsupported lexical dependency";
  (match initializer_dependencies
     "let test = let solve = REWRITE_TAC[GSYM NOT_FALSE_THM] THENL [REFL_TAC; MAP_EVERY EXISTS_TAC [`T`]] in let fact = prove (`T`,solve) in fun () -> fact;;"
   with
   | [["solve",Miz3_source_expression.Closed_expression _]] -> ()
   | _ -> failwith "missing closed composition in an eager proof");
  if initializer_dependencies
     "let test = let rule = unavailable in let solve = REWRITE_TAC[rule] THEN REFL_TAC in let fact = prove (`T`,solve) in fun () -> fact;;" <> []
  then failwith "accepted a closed composition with a private rewrite rule";
  if initializer_dependencies
     "let test = let solve = REWRITE_TAC[arbitrary_initializer ()] THEN REFL_TAC in let fact = prove (`T`,solve) in fun () -> fact;;" <> []
  then failwith "accepted an arbitrary rewrite-rule initializer";
  (match initializer_dependencies
     "let test = let solve = let goal = `T` in let helper _ = goal in REPEAT GEN_TAC THEN W (fun g -> ACCEPT_TAC (prove (helper g, REWRITE_TAC[]))) in let fact = prove (`T`,solve) in fun () -> fact;;"
   with
   | [["solve",Miz3_source_expression.Closed_expression _]] -> ()
   | _ -> failwith "missing closed tactic with a deferred local helper");
  if initializer_dependencies
     "let test = let solve = let goal = arbitrary_initializer () in REPEAT GEN_TAC THEN W (fun _ -> EXISTS_TAC goal) in let fact = prove (`T`,solve) in fun () -> fact;;" <> []
  then failwith "accepted a closed tactic with an eager computation";
  (match initializer_dependencies
     "let test = let goal = `review_definition = T` in let def = new_definition goal in let eq = (REWRITE_CONV [def] THENC PURE_REWRITE_CONV []) `review_definition` in let fact = prove (`review_definition`,REWRITE_TAC[eq]) in fun () -> fact;;"
   with
   | [["eq",Miz3_source_expression.Proof _];["def",Miz3_source_expression.Proof _];[]] -> ()
   | _ -> failwith "missing the lexical definition and applied rewrite conversion");
  if initializer_dependencies
     "let test = let cv = REWRITE_CONV [] THENC REWRITE_CONV [] in fun goal -> cv goal;;" <> []
  then failwith "treated an unapplied conversion as a theorem";
  let terminal_initializers source = inspect_initializer source (fun _ expression ->
    let captured = ref [] in
    let record _ loc dependencies rhs = captured := (loc,dependencies) :: !captured; rhs in
    ignore(Miz3_source_expression.initial_expression_proofs ~terminal:record record expression);
    !captured) in
  (match terminal_initializers
     "let test = let returned = let first = prove (`T`,REWRITE_TAC[]) in prove (`T`,ACCEPT_TAC first) in let last = prove (`T`,ACCEPT_TAC returned) in last;;"
   with
   | [_,["returned",Miz3_source_expression.Proof terminal];
      inner,["first",Miz3_source_expression.Proof first]; premise,[]]
        when terminal=inner && first=premise -> ()
   | _ -> failwith "forwarded local theorem lost the original terminal proof");
  (match terminal_initializers
     "let test = let returned = let first = prove (`T`,REWRITE_TAC[]) in let discarded = prove (`T`,ACCEPT_TAC first) in TRUTH in let last = prove (`T`,ACCEPT_TAC returned) in last;;"
   with
   | [_,["first",Miz3_source_expression.Proof first]; premise,[]] when first=premise -> ()
   | _ -> failwith "a discarded proof was incorrectly forwarded as the result");
  let deferred_initializers source = inspect_initializer source (fun _ expression ->
    let captured = ref [] in
    let eager _ _ _ _ = failwith "treated a deferred proof as eager" in
    let deferred _ _ dependencies rhs = captured := dependencies :: !captured; rhs in
    ignore(Miz3_source_expression.initial_expression_proofs ~deferred eager expression);
    !captured) in
  if deferred_initializers
       "let test t = let fact = prove (`T`, REWRITE_TAC[]) in (fact,t);;" <> [[]] ||
     deferred_initializers
       "let test t = let fact = prove (`?n. n = 0`, EXISTS_TAC t THEN REFL_TAC) in fact;;" <> [] ||
     initializer_dependencies
       "let test t = let fact = prove (`T`, REWRITE_TAC[]) in (fact,t);;" <> []
  then failwith "incorrect scope for a selected deferred proof";
  let eager_argument_dependencies source = inspect_initializer source (fun _ expression ->
    let captured = ref [] in
    let record _ _ dependencies rhs = captured := dependencies :: !captured; rhs in
    let unchanged _ _ _ rhs = rhs in
    ignore(Miz3_source_expression.initial_expression_proofs ~deferred:unchanged
      ~argument_proofs:record unchanged expression);
    !captured) in
  let tactic_argument =
    "let test = prove (`T`, ASSUME_TAC (prove (`T`, REWRITE_TAC[])) THEN REWRITE_TAC[]);;" in
  if eager_argument_dependencies tactic_argument <> [[]] ||
     initializer_dependencies tactic_argument <> [] ||
     eager_argument_dependencies
       "let test = prove (`T`, CONJ_TAC THENL [MP_TAC (prove (`T`, REWRITE_TAC[])); ALL_TAC]);;" <> [[]] ||
     eager_argument_dependencies
       "let test t = prove (`T`, ASSUME_TAC (prove (`T`, t)) THEN ALL_TAC);;" <> []
  then failwith "incorrect scope or selection for a proof passed to a tactic";
  let proof_with_eager_rule =
    "let test = prove (`T`, let rule = MESON[] `T` in let fact = prove (`T`, REWRITE_TAC[]) in ACCEPT_TAC fact);;" in
  let eager_rule_prefix source = inspect_initializer source (fun _ expression ->
    match Miz3_source_expression.eager_tactic ~preserve_rule_initializers:true expression with
    | Some (bindings,tail) ->
        List.map (fun b -> fst (Miz3_source_expression.call b.Parsetree.pvb_expr [])) bindings,
        fst (Miz3_source_expression.call tail [])
    | None -> [],"") in
  if eager_rule_prefix proof_with_eager_rule <> (["MESON";"prove"],"ACCEPT_TAC") ||
     eager_rule_prefix "let test = prove (`T`, let deferred () = MESON[] `T` in ALL_TAC);;" <> ([],"") ||
     inspect_initializer proof_with_eager_rule
       (fun _ expression -> Miz3_source_expression.eager_tactic expression <> None)
  then failwith "incorrect source span after a preserved eager rule";
  let local_prover_calls source_form source = inspect_initializer source (fun _ expression ->
    let captured = ref [] in
    ignore(Miz3_source_expression.initial_expression_proofs ~source_form
      (fun _ _ _ rhs -> captured := fst(Miz3_source_expression.call rhs []) :: !captured; rhs) expression);
    !captured) in
  let eager_prover =
    "let test = let prove_here goal = prove(goal,REFL_TAC) in let th = prove_here `p <=> p` in fun () -> th;;" in
  if local_prover_calls false eager_prover <> ["prove_here"] ||
     local_prover_calls true eager_prover <> ["prove"] ||
     local_prover_calls false
       "let test = let prove_here goal = prove(goal,REFL_TAC) in fun goal -> prove_here goal;;" <> [] ||
     local_prover_calls false
       "let test = let prove_here goal = prove(goal,REFL_TAC) in let prove_here = unavailable in let th = prove_here `p <=> p` in fun () -> th;;" <> []
  then failwith "incorrect eager application of a local prover";
  if not (returns_functions "let test = FIRST_CONV [REWR_CONV TRUTH];;" &&
          returns_functions "let test = (REWR_CONV TRUTH, REWRITE_RULE []);;") ||
     returns_functions "let test = (REWR_CONV TRUTH, TRUTH);;" ||
     returns_functions "let test = REFL `T`;;" ||
     not (inspect_initializer
       "let test = let premise = TRUTH in REWR_CONV premise THENC (unavailable_conversion []);;"
       (fun _ -> Miz3_binding_log.returns_composed_tactic)) ||
     not (inspect_initializer
       "let test = let premise = TRUTH in ACCEPT_TAC premise THEN (unavailable_tactic []);;"
       (fun _ -> Miz3_binding_log.returns_composed_tactic)) ||
     not (inspect_initializer
       "let test = let rec run x = run x in (run, fun x -> x);;"
       (fun _ -> Miz3_binding_log.returns_syntactic_functions)) ||
     inspect_initializer
       "let test = let run x = x in let run,other = (TRUTH, fun x -> x) in (run,other);;"
       (fun _ -> Miz3_binding_log.returns_syntactic_functions) ||
     not (inspect_initializer
       "let test = let witness = prove (`?x:bool. x`, MESON_TAC[]) in new_type_definition \"review_type\" (\"review_make\",\"review_dest\") witness;;"
       (fun _ -> Miz3_binding_log.returns_definition_with_witness)) ||
     not (inspect_initializer
       "let test = let witness = prove (`?x:bool. x`, MESON_TAC[]) in new_specification [\"review_witness\"] (REWRITE_RULE [] witness);;"
       (fun _ -> Miz3_binding_log.returns_definition_with_witness)) ||
     not (inspect_initializer
       "let test = let witness = prove (`?x:bool. x`, MESON_TAC[]) in REWRITE_RULE [] (new_type_definition \"review_type\" (\"review_make\",\"review_dest\") witness);;"
       (fun _ -> Miz3_binding_log.returns_definition_with_witness)) then
    failwith "incorrect eager local proof initializer classification";
  let initial = Miz3_parse_scope.snapshot () in
  install_parser ("miz3_scope_regression",(fun _ -> raise Noparse));
  let extended = Miz3_parse_scope.snapshot () in
  delete_parser "miz3_scope_regression";
  Miz3_parse_scope.with_syntax extended (fun () ->
    if not (List.mem_assoc "miz3_scope_regression" (installed_parsers ())) then
      failwith "source parser was unavailable");
  if not (Miz3_parse_scope.same initial (Miz3_parse_scope.snapshot ())) then
    failwith "temporary source parser escaped its binding";
  let moved lines =
    let used=ref false in
    ignore(Miz3_readable.intermediate (Some used) "consequence [final_fact]"
      (lines,Miz3_readable.By "MESON_TAC, intermediate")); !used in
  if not(moved ["now [intermediate]";"  assume P [a];";"  thus P by a;";"end;"]) ||
     not(moved ["P [intermediate]";"proof";"  let x be num;";"  thus P by MESON_TAC;";"end;"]) ||
     moved ["P [intermediate]";"proof";"  let x be num;"] ||
     moved ["let x be num;";"P x [intermediate] by MESON_TAC;"] ||
     moved ["set k = m+1;";"P k [intermediate] by MESON_TAC;"] ||
     moved ["thus P";"proof";"  let x be num;";"qed by MESON_TAC;"]
  then failwith "scope of a closed intermediate subproof";
  let check_set_step issue goal script markers =
    match Miz3_hol_input.tactic_sketch (prooftree_of_script ([],goal) script) with
    | Miz3_hol_input.Sketch(method_name,step) when String.starts_with ~prefix:"readable-" method_name ->
        let text=string_of_miz3_theorem step in
        if not(List.for_all (contains text) markers) || contains text "MIZ3_HOL_BRANCHES" then failwith issue;
        let old= !horizon in
        Fun.protect ~finally:(fun () -> horizon:=old) (fun () ->
          List.iter (fun h -> horizon:=h; by_item_cache:=undefined; just_cache:=undefined;
            exact issue (run_script(goal,script)) (thm_of_string text)) [0;1])
    | _ -> failwith issue in
  check_set_step "match the quantified induction case before rewriting"
    `!h i (l1:A list) l2.
       HD (APPEND l1 (CONS h l2)) = HD (APPEND l1 (CONS h (CONS i l2)))`
    [Tac("STRIP_TAC",STRIP_TAC);Tac("STRIP_TAC",STRIP_TAC);
     Tac("LIST_INDUCT_TAC",LIST_INDUCT_TAC);
     Tac("ASM_REWRITE_TAC [HD; APPEND]",ASM_REWRITE_TAC [HD; APPEND])]
    ["[base]";"now [step]";"qed by LIST_INDUCT_TAC, base, step;"];
  let inters = prove (`!X (a:A->bool). a IN X ==> INTERS X SUBSET a`,
    REWRITE_TAC [SUBSET;IN_INTERS] THEN MESON_TAC [IN]) in
  let published = {|!(X:(A->bool)->bool) A. (A IN X ==> INTERS X SUBSET A)
proof
  let X be (A->bool)->bool;
  let A be A->bool;
  A IN X ==> (forall x. (forall t. t IN X ==> x IN t) ==> x IN A) [sufficient] by MESON_TAC [IN];
qed by REWRITE_TAC [SUBSET; IN_INTERS], sufficient;|} in
  let rewrites=basic_rewrites () and old_horizon= !horizon in
  Fun.protect ~finally:(fun () -> set_basic_rewrites rewrites; horizon:=old_horizon)
    (fun () ->
       extend_basic_rewrites [IN];
       List.iter (fun h -> horizon:=h; by_item_cache:=undefined; just_cache:=undefined;
         exact "cited formula after Jordan extends basic rewrites" inters (thm_of_string published)) [0;1]);
  let k=Tac("ABBREV_TAC `k=m+1`",ABBREV_TAC `k=m+1`) in
  check_set_step "implicit abbreviation under a changed hypothesis"
    `!m:num. m+1 < 3 ==> m+1 <= 4`
    [Tac("GEN_TAC",GEN_TAC);Tac("DISCH_TAC",DISCH_TAC);k;Tac("ASM_ARITH_TAC",ASM_ARITH_TAC)]
    ["set k = m + 1;";"k <= 4 [result]";"qed by result;"];
  check_set_step "named abbreviation for an explicit source expansion"
    `!m:num. m+1=(m+1)+0`
    [Tac("GEN_TAC",GEN_TAC);k;Tac("EXPAND_TAC \"k\"",EXPAND_TAC "k");
     Tac("REWRITE_TAC [ADD_CLAUSES]",REWRITE_TAC [ADD_CLAUSES])]
    ["set k = m + 1 [definition]";"by SYM, definition";"by SUBS, definition, result"];
  let parsed_set s =
    let source=parse_term s in
    let error,tm=term_of_hol false (frees source) (lex2 s) in
    if error<>0 || not(aconv tm source) then failwith ("changed set scope: " ^ s);
    tm in
  let nested="{x:num | x IN {y | y < x}}" in
  if parsed_set nested<>parsed_set nested then failwith "unstable nested set notation";
  let written=parsed_set {|GSPEC (\visible. ?x:num. SETSPEC visible (x<1) x)|} in
  if fst(dest_var(bndvar(rand written)))<>"visible" then failwith "renamed a written binder";
  let cart=concl FINITE_CART in
  let compact=miz3_compact_term1 "" 0 cart in
  let err,again=term_of_hol true (frees cart) (lex2 compact) in
  if err<>0 || not(aconv again cart) || not(String.contains compact '{') ||
     contains compact "((==>) :" then failwith "lost cartesian product notation";
  if not(can get_const_type "from") then new_constant("from",`:num->num->bool`);
  let keyword_goal = `!n. n IN from 0 ==> n IN from 0` in
  let keyword_text = String.trim(miz3_compact_term1 "" 0 keyword_goal) in
  if not(contains keyword_text "(from) 0") || String.contains keyword_text ':' then
    failwith ("over-annotated HOL keyword: " ^ keyword_text);
  exact "parenthesized HOL keyword in a Miz3 claim" (prove(keyword_goal,MESON_TAC[]))
    (thm_of_string (keyword_text ^ " by MESON_TAC;"));
  let vector_claim =
    `!(x:num->real).
       x IN {x | !i. ~(i IN 1..n) ==> x i = &0}
       ==> (lambda i. if 1 <= i /\ i <= n then x i else &0)
           IN miz3_render_span (IMAGE miz3_render_basis (1..n):real^N->bool)` in
  let compound_vector_claim =
    mk_conj(vector_claim,
      `(!(x:num->real).
          x IN {x | !i. ~(i IN 1..n) ==> x i = &0}
          ==> (\i. if 1 <= i /\ i <= n then
                ((lambda j. if 1 <= j /\ j <= n then x j else &0):real^N)$i
                else &0) = x) /\
       (!(y:real^N).
          y IN miz3_render_span (IMAGE miz3_render_basis (1..n))
          ==> (lambda i. if 1 <= i /\ i <= n then y$i else &0) = y)`) in
  let aliases = !reverse_interface_mapping and types = !print_types_of_subterms in
  Fun.protect ~finally:(fun () -> reverse_interface_mapping := aliases;
    print_types_of_subterms := types) (fun () ->
    reverse_interface_mapping := false;
    let check_text tm written =
      let err,reparsed=term_of_hol false (frees tm) (lex2 written) in
      if err<>0 || not(aconv tm reparsed) || contains written "(((!) :" ||
         contains written "((GSPEC :" then failwith ("over-annotated HOL term: " ^ written) in
    print_types_of_subterms := 1;
    let check tm = check_text tm (miz3_compact_term1 "" 0 tm) in
    check `real_of_num (m + 1)`;
    check `int_of_num 0`;
    let written=miz3_compact_term1 "" 0 vector_claim in
    check_text vector_claim written;
    if not(String.contains written '{') || not(contains written "lambda") then
      failwith ("lost vector claim notation: " ^ written);
    check `!(x:num->real).
       x IN {x | !i. ~(i IN 1..n) ==> x i = &0}
       ==> (\i. if 1 <= i /\ i <= n then
             ((lambda j. if 1 <= j /\ j <= n then x j else &0):real^N)$i
             else &0) = x`;
    print_types_of_subterms := 2;
    let compound_written=miz3_compact_term1 "" 0 compound_vector_claim in
    check_text compound_vector_claim compound_written;
    if String.length compound_written > 1000 || not(contains compound_written "$i") then
      failwith ("lost vector notation in a compound claim: " ^ compound_written);
    let nested_matrix_claim =
      `!m n. ((lambda i j. if i = j then &0
                 else ((lambda k l. &1):real^N^N)$i$j):real^N^N)$m$n = &1` in
    let matrix_written=miz3_compact_term1 "" 0 nested_matrix_claim in
    check_text nested_matrix_claim matrix_written;
    if String.length matrix_written > 400 then
      failwith ("lost nested matrix notation: " ^ matrix_written);
    let step=string_of_substep "" (Have(vector_claim,[],No_steps)) in
    check_text vector_claim step;
    if String.length step > String.length written + 2 then
      failwith ("over-annotated generated proof step: " ^ step));
  let predicate=parse_term "P (CONS (h:num) t)" and arithmetic=parse_term "MAX m n + 1" in
  let grammar=Miz3_parse_scope.snapshot () in
  Fun.protect ~finally:(fun () -> Miz3_parse_scope.restore grammar) (fun () ->
    parse_as_infix ("::",(23,"right")); override_interface("::",parse_term "CONS");
    parse_as_infix ("::+",(23,"right")); override_interface("::+",parse_term "MAX");
    let require_print tm expected =
      let aliases= !the_interface in
      let printed=String.trim(miz3_compact_term1 "" 0 tm) in
      let err,term=term_of_hol false (frees tm) (lex2 printed) in
      if printed<>expected || err<>0 || not(aconv term tm) || !the_interface!=aliases
      then failwith ("unreadable HOL alias: " ^ printed) in
    require_print predicate "P (CONS h t)";
    require_print arithmetic "MAX m n + 1");
  let internal = mk_var("GEN%PVAR%123",bool_ty) in
  roundtrip "internal HOL binder spelling" (mk_forall(internal,mk_eq(internal,internal)));
  let s = `{SUC n | n IN s}` and t = `{SUC n | n IN t}` in
  roundtrip_with "ordered rewrite on repeated comprehensions"
    "REWRITE_TAC[EQ_SYM_EQ]" (REWRITE_TAC[EQ_SYM_EQ])
    (mk_eq(mk_neg(mk_eq(s,t)),mk_neg(mk_eq(t,s))));
  let check_direct source expected =
    let expr=Miz3_hol_input.source_ast source in
    let original=exec_thm source in
    let goal=concl original in
    let tree=Miz3_hol_input.tree goal [Tac("original rule",ACCEPT_TAC original)] in
    match Miz3_hol_input.direct_rule expr goal tree with
    | Some(Miz3_hol_input.Sketch("readable-direct",step)) ->
        let written=string_of_miz3_theorem step in
        if not(contains written expected) || contains written "ACCEPT_TAC" ||
           contains written "parse_term" then failwith ("direct rule wording: " ^ written);
        exact "source rule" original (thm_of_string written)
    | _ -> failwith ("direct rule was unavailable: " ^ source) in
  let ring=miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml")
                "miz3_numeric_ring_source" in
  if not(contains ring "by NUM_RING;") then failwith "missing ring procedure citation";
  exact "quoted ring rule" miz3_numeric_ring_source (thm_of_string ring);
  List.iter (fun (name,original) ->
    let body=miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml") name in
    exact name original (thm_of_string body))
    ["miz3_conjunction_fold",miz3_conjunction_fold;
     "miz3_local_conjunction_fold",miz3_local_conjunction_fold;
     "miz3_normalized_left",miz3_normalized_left;
     "miz3_specialized_subset",miz3_specialized_subset;
     "miz3_normalized_right",miz3_normalized_right;
     "miz3_vacuous_projection",miz3_vacuous_projection;
     "miz3_ground_projection",miz3_ground_projection];
  let source=Filename.concat !hol_dir "miz3/test_hol_import.ml" in
  let written=miz3_of_hol_text source "miz3_parallel_private_lemmas" in
  exact "parallel private proof scopes" miz3_parallel_private_lemmas (thm_of_string written);
  let x=Miz3_hol_input.source_ast
    "let p = prove (`T`, ACCEPT_TAC TRUTH) and q = prove (`F ==> F`, TAUT_TAC) in ACCEPT_TAC p" in
  (match x.Parsetree.pexp_desc with
   | Parsetree.Pexp_let(r,bs,body) ->
       let kept=Miz3_hol_input.text (Miz3_hol_input.printed_let x r bs body) in
       if contains kept "TAUT_TAC" || not(contains kept "TRUTH") then
         failwith "unused private sibling proof in a citation"
   | _ -> failwith "expected parallel private proof bindings");
  check_direct "TAUT `!p q. p /\\ q ==> p`" "by TAUT;";
  check_direct "time ARITH_RULE `!n. n+0=n`" "by ARITH_RULE;";
  check_direct "CONJUNCT1 ADD_CLAUSES" "by CONJUNCT1 ADD_CLAUSES;";
  check_direct "INT_OF_REAL_THM REAL_ADD_SYM" "by INT_OF_REAL_THM REAL_ADD_SYM;";
  check_direct "NUM_REDUCE_CONV `2+2`" "by NUM_REDUCE_CONV `2+2`;";
  (match by_item_of_toks (lex2 "sufficient_unknown_42") with
   | Label "sufficient_unknown_42" -> () | _ -> failwith "unbound local label");
  (match by_item_of_toks (lex2 "miz3_counted_source") with
   | Thm(_,th) -> exact "OCaml theorem with a lowercase name" th miz3_counted_source
   | _ -> failwith "hid a bound OCaml value behind a label");
  miz3_counted_calls := 0;
  let prior_timeout= !timeout in
  let counted=Fun.protect ~finally:(fun () -> timeout:=prior_timeout) (fun () ->
    timeout:=17;
    miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml") "miz3_counted_source") in
  if !miz3_counted_budget<>17 then failwith "direct source rule lost its proof budget";
  if !miz3_counted_calls<>1 || not(contains counted "by MIZ3_COUNTED_RULE;") then
    failwith (Printf.sprintf "direct citation ran the source rule %d times" !miz3_counted_calls);
  exact "counted citation" miz3_counted_source (thm_of_string counted);
  miz3_counted_calls := 0;
  let counted=miz3_of_hol_text (Filename.concat !hol_dir "miz3/test_hol_import.ml")
              "miz3_counted_tactic_source" in
  if !miz3_counted_calls<>1 || not(contains counted "by MIZ3_COUNTED_TAC;") then
    failwith (Printf.sprintf "single tactic ran %d times" !miz3_counted_calls);
  exact "single tactic citation" miz3_counted_tactic_source (thm_of_string counted);
  let open_goal_rejected =
    try ignore(Miz3_hol_input.proved_sketch ~expected:`p:bool` ~scope:Fun.id ~printed:Fun.id
      (Miz3_hol_input.source_ast "`p:bool`") (Miz3_hol_input.source_ast "ALL_TAC")); false
    with Failure _ -> true in
  if not open_goal_rejected then failwith "returned an unproved single-tactic fallback";
  let labels steps=List.map (function Tac(name,_) -> name | _ -> failwith "unexpected refinement branch") steps in
  if labels (Miz3_input_values.refinement_tail ALL_TAC ALL_TAC)<>["LABEL_ALL_TAC"] ||
     labels (Miz3_input_values.refinement_tail DISCH_TAC ALL_TAC)<>["!EVERY_STEP_TAC";"LABEL_ALL_TAC"]
  then failwith "incorrect source refinement hook";
  let checked_tree=prooftree_of_script ([],`!p:bool. p ==> p`)
    [Tac("GEN_TAC",GEN_TAC);Tac("unavailable_old_noop",ALL_TAC);
     Tac("DISCH_TAC",DISCH_TAC);Tac("FIRST_ASSUM ACCEPT_TAC",FIRST_ASSUM ACCEPT_TAC)] in
  let body=string_of_miz3_theorem (step_of_prooftree "" 1 [] checked_tree) in
  if contains body "unavailable_old_noop" then failwith "cited a redundant goal step";
  exact "identical labelled child" (TAUT `!p:bool. p ==> p`) (thm_of_string body);
  let renamed = `(!n:num. P n) ==> (!k:num. P k)` in
  let tree = prooftree_of_script ([],renamed)
    [Tac("DISCH_TAC",DISCH_TAC);Tac("unused_source_search",FIRST_ASSUM ACCEPT_TAC)] in
  let body = string_of_miz3_theorem (step_of_prooftree "" 1 [] tree) in
  if contains body "unused_source_search" then failwith "reproved a visible alpha-equivalent assumption";
  exact "visible quantified assumption" (prove(renamed,DISCH_THEN ACCEPT_TAC)) (thm_of_string body);
  let name="review_definition_matching" in
  let original=define `review_definition_matching = T` in
  let prior= !the_definitions in
  Fun.protect ~finally:(fun () -> the_definitions:=prior) (fun () ->
    let competing=TRANS original (SYM (TAUT `(T /\ T) = T`)) in
    the_definitions := competing :: prior;
    let ambiguous=try ignore(Miz3_import_facts.definition name); false with Failure _ -> true in
    if not ambiguous then failwith "unqualified ambiguous definition";
    match Miz3_hol_history.original_definition original with
    | Some reference ->
        let text=Miz3_hol_input.text reference in
        if not(contains text "definition_with_digest") then failwith "missing exact definition lookup";
        exact "definition with a competing equation" original (exec_thm text)
    | None -> failwith "lost the original definition among competing equations");
  let digit=new_basic_definition `miz3_raw_digit = (\n:num. 10 * n + 1)` in
  let rules=[digit; NUMERAL; DENUMERAL MULT_CLAUSES; ARITH_SUC; ARITH_PRE; ARITH_ADD; ARITH_ZERO] in
  List.iter (fun goal ->
    let original=prove(goal,REWRITE_TAC rules) in
    match Miz3_hol_history.private_numeric_identity original with
    | Miz3_hol_input.Sketch(_,step) ->
        exact "raw numeral in a private goal" original (thm_of_string (string_of_miz3_theorem step))
    | _ -> failwith "missing proof for a private raw numeral goal")
    [`SUC _0 = miz3_raw_digit _0`; `PRE (miz3_raw_digit _0) = _0`];
  print_endline "Miz3 HOL import regression passed";;

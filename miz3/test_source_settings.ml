(* Run in a fresh stock HOL core, before loading Jordan/tactics_refine.ml. *)
needs "miz3/miz3_binding_log.ml";;
needs "miz3/miz3_source_scope.ml";;
Miz3_binding_log.install !hol_dir;;
Miz3_source_scope.install ();;
needs "miz3/make.ml";;
loadt "Jordan/tactics_refine.ml";;

let test_miz3_source_settings () =
  let initial_labels = !labels_flag and initial_step = !EVERY_STEP_TAC in
  let observe name = Miz3_binding_log.capture_value ("Jordan/test.ml",1,0,name) TRUTH in
  let during name = Miz3_source_scope.at ("@binding:Jordan/test.ml:1:0:" ^ name ^ ":0") in
  let check flag step =
    if !labels_flag<>flag || !EVERY_STEP_TAC!=step then failwith "incorrect refinement settings" in
  Fun.protect ~finally:(fun () -> labels_flag:=initial_labels; EVERY_STEP_TAC:=initial_step)
    (fun () ->
      observe "early";
      labels_flag:=true; EVERY_STEP_TAC:=NO_TAC; observe "middle";
      labels_flag:=false; EVERY_STEP_TAC:=ALL_TAC;
      during "early" (fun () -> check initial_labels initial_step);
      check false ALL_TAC;
      let raised = try during "middle" (fun () -> check true NO_TAC; raise Exit); false
                   with Exit -> true in
      if not raised then failwith "missing test exception";
      check false ALL_TAC);;

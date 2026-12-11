(* Bounded workers isolate HOL replay, compiler caches and tactic timeouts. *)
unset_jrh_lexer;;
module Miz3_hol_jobs = struct
  let write path s =
    let tmp = path ^ ".tmp" in
    let oc = open_out_bin tmp in
    Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc s);
    Sys.rename tmp path
  let mkdir d =
    try Unix.mkdir d 0o755 with Unix.Unix_error(Unix.EEXIST,_,_) when Sys.is_directory d -> ()
  let key id = Digest.to_hex (Digest.string id)
  let cell s = String.map (function '\t' | '\r' | '\n' -> ' ' | c -> c) s
  let run ~jobs ~seconds ~work ~failed items =
    if jobs < 1 || seconds <= 0. then invalid_arg "Miz3 batch limits";
    let pending = Queue.create () in List.iter (fun item -> Queue.add item pending) items;
    let running = ref [] in
    let launch e =
      flush_all ();
      match Unix.fork () with
      | 0 ->
        let null = Unix.openfile "/dev/null" [Unix.O_WRONLY] 0 in
        Unix.dup2 null Unix.stdout; Unix.dup2 null Unix.stderr; Unix.close null;
        timeout := max 1 (int_of_float (ceil seconds));
        (try work e; exit_proc := ignore; exit 0 with ex ->
          failed e "worker_failed" (Printexc.to_string ex); exit_proc := ignore; exit 1)
      | pid -> running := (pid,e,Unix.gettimeofday ())::!running in
    let sweep (pid,e,start) = match Unix.waitpid [Unix.WNOHANG] pid with
      | 0,_ when Unix.gettimeofday () -. start < seconds -> true
      | 0,_ ->
          Unix.kill pid Sys.sigkill; ignore(Unix.waitpid [] pid);
          failed e "timeout" (Printf.sprintf "%.0fs" seconds); false
      | _,Unix.WEXITED 0 -> false
      | _,Unix.WEXITED code -> failed e "worker_failed" (Printf.sprintf "worker exit %d" code); false
      | _,Unix.WSIGNALED signal -> failed e "worker_failed" (Printf.sprintf "worker received OCaml signal %d" signal); false
      | _,Unix.WSTOPPED signal -> failed e "worker_failed" (Printf.sprintf "worker stopped on OCaml signal %d" signal); false in
    Fun.protect ~finally:(fun () -> List.iter (fun (pid,_,_) ->
      try Unix.kill pid Sys.sigkill; ignore(Unix.waitpid [] pid) with Unix.Unix_error _ -> ()) !running)
      (fun () ->
        while not (Queue.is_empty pending) || !running <> [] do
          while List.length !running < jobs && not (Queue.is_empty pending) do launch (Queue.take pending) done;
          running := List.filter sweep !running;
          if !running <> [] then ignore(Unix.select [] [] [] 0.03)
        done)
end;;
set_jrh_lexer;;

(* Each request starts from the same unmodified core process. All changes to
   the HOL signature, overloads, and OCaml toplevel are private to the child. *)
#load "unix.cma";;
unset_jrh_lexer;;
let miz3_launch script log pidfile =
  flush_all ();
  match Unix.fork () with
  | 0 ->
      ignore (Unix.setsid ());
      let fd = Unix.openfile log [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC] 0o600 in
      Unix.dup2 fd Unix.stdout; Unix.dup2 fd Unix.stderr; Unix.close fd;
      let status = try use_file_raise_failure := true; loadt script; 0 with ex ->
        prerr_endline (Printexc.to_string ex); 1 in
      flush_all (); Stdlib.exit status
  | pid ->
      let oc = open_out pidfile in output_string oc (string_of_int pid); close_out oc;;
set_jrh_lexer;;

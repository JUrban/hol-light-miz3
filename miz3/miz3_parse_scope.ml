(* HOL source files can install a temporary grammar for a theorem quotation. *)
module Miz3_parse_scope = struct
  let snapshot () =
    !the_interface,!the_overload_skeletons,reserved_words (),binders (),prefixes (),
    infixes (),installed_parsers ()

  let same_parsers xs ys = xs == ys ||
    (try List.for_all2 (fun (n,p) (m,q) -> n=m && p==q) xs ys
     with Invalid_argument _ -> false)

  let same (i,o',r,b,p,f,u) (i',o'',r',b',p',f',u') =
    i==i' && o'==o'' && r=r' && b=b' && p=p' && f=f' && same_parsers u u'

  let restore (i,o',r,b,p,f,u) =
    the_interface := i; the_overload_skeletons := o';
    let now = reserved_words () in
    if now <> r then (unreserve_words (subtract now r); reserve_words (subtract r now));
    let now = binders () in
    if now <> b then (List.iter unparse_as_binder (subtract now b); List.iter parse_as_binder (subtract b now));
    let now = prefixes () in
    if now <> p then (List.iter unparse_as_prefix (subtract now p); List.iter parse_as_prefix (subtract p now));
    let now = infixes () in
    if now <> f then (List.iter (unparse_as_infix o fst) now; List.iter parse_as_infix f);
    let now = installed_parsers () in
    if not (same_parsers now u) then
      (List.iter (delete_parser o fst) now; List.iter install_parser (List.rev u))

  let enter syntax =
    let previous = snapshot () in
    if same previous syntax then (fun () -> ()) else
    (restore syntax; fun () -> restore previous)

  let with_syntax syntax f =
    let finish = enter syntax in Fun.protect ~finally:finish f
end;;

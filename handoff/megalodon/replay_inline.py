#!/usr/bin/env python3
"""Recover original lexical scopes by observing the checked edition's inline proofs."""

import argparse
from pathlib import Path

from replay_archive import TREE, freeze_reader, link_inputs, ml_string, session
from release_miz3_sources import proof_text
from render_edition import digest, jsonl, read_lines, revision, write
from verify_miz3_sources import verify_script


def run(args):
    reference = args.edition / "miz3-reference"
    if revision(args.host) != (reference / "revision.txt").read_text().strip():
        raise ValueError("original host and source edition revisions differ")
    args.out.mkdir(parents=True, exist_ok=True)
    link_inputs(args.input, args.out)
    rows = [r for r in read_lines(args.input / "inputs.jsonl")
            if r["file"] in args.expect and (not args.selector or r["selector"] in args.selector)]
    if not rows:
        raise ValueError("no inline proof selectors matched")
    jsonl(args.out / "inputs.jsonl", rows)
    quote_dir = args.out / "quotes"
    outputs = args.out / "traces"
    outputs.mkdir(exist_ok=True)
    sources = {r["file"]: (args.edition / r["file"]).read_bytes() for r in rows}
    ids = {r["selector"] for r in rows}
    for row in rows:
        text = proof_text(sources[row["file"]], row)
        archived = args.input / "inputs" / (row["key"] + ".miz")
        if archived.read_bytes() != text or digest(archived) != row["proof_sha256"]:
            raise ValueError(f"inline quote differs from staged archive at {row['selector']}")
        prefix = row.get("standalone_prefix", "").encode()
        write(quote_dir / (row["key"] + ".miz"), text[len(prefix):])
    expected = args.out / "selectors.txt"
    write(expected, ("\n".join(sorted(ids)) + "\n").encode())
    reader, _ = freeze_reader(args.out)
    code = verify_script(args.edition, reference, args.out, args.load, args.expect, runtime=reader,
                         stock=args.host, step_seconds=args.seconds)
    capture = f'''
loadt {ml_string(reader / 'capture.ml')};;
let miz3_sketch_inline_ids = Hashtbl.create 32;;
List.iter (fun id -> Hashtbl.replace miz3_sketch_inline_ids id ())
  (String.split_on_char '\\n' (Miz3_hol_recheck.read {ml_string(expected)}));;
Miz3_inline.trace_selected := (fun id -> Hashtbl.mem miz3_sketch_inline_ids id);;
Miz3_inline.on_trace := (fun id text th steps ->
  let key = Miz3_hol_jobs.key id in
  let quote = Filename.concat {ml_string(quote_dir)} (key ^ ".miz") in
  if text <> Miz3_hol_recheck.read quote then failwith ("inline reader received a different quote at " ^ id);
  let out = Filename.concat {ml_string(outputs)} key in
  Miz3_hol_jobs.write (out ^ ".json") (Miz3_sketch_capture.encode ~quote:text id th steps ^ "\\n");
  Miz3_hol_jobs.write (out ^ ".tsv") (id ^ "\\tchecked\\tinline original lexical scope\\n"));;
'''
    sentinel = "hol_dir := "
    if code.count(sentinel) != 1:
        raise ValueError("no unique setup point in native verifier")
    code = code.replace(sentinel, capture + sentinel, 1)
    write(args.out / "replay.ml", code.encode())
    session(args.host, "use_file_raise_failure := true;;\n" + code,
            args.out / "replay.log", "MIZ3_INLINE_COMPLETE")
    if any(not (outputs / (r["key"] + ".json")).exists() for r in rows):
        raise ValueError("inline verifier completed without capturing every requested trace")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--host", type=Path, required=True)
    p.add_argument("--edition", type=Path, default=TREE)
    p.add_argument("--input", type=Path, required=True, help="verified archive staging directory")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--load", action="append", required=True)
    p.add_argument("--expect", action="append", required=True)
    p.add_argument("--selector", action="append")
    p.add_argument("--seconds", type=int, default=30)
    args = p.parse_args()
    for attr in ("host", "edition", "input", "out"):
        setattr(args, attr, getattr(args, attr).resolve())
    run(args)


if __name__ == "__main__":
    main()

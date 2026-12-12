#!/usr/bin/env python3
"""Export the actual type and constant definitions of an ordered HOL context."""

import argparse
import json
from pathlib import Path

from render_edition import PIN, revision, write
from replay_archive import ml_string, session


def run(args):
    settings = json.loads((args.hol2mg / f"profiles/{args.profile}.json").read_text())
    commit = settings["hol_light_commit"]
    if revision(args.host) != commit or revision(args.hol2mg) != PIN:
        raise ValueError("HOL host and hol2mg must match the pinned revisions")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    staged = args.out.with_suffix(".jsonl.partial")
    script = ['use_file_raise_failure := true;;', '#load "unix.cma";;']
    loads = args.load or settings["roots"]
    script += [f"needs {ml_string(f)};;" for f in loads]
    script += [f"Unix.putenv \"HOL2MG_PROFILE\" {ml_string(args.profile)};;",
               f"Unix.putenv \"HOL2MG_HOL_COMMIT\" {ml_string(commit)};;",
               f"loadt {ml_string(args.hol2mg / 'hol_export/export.ml')};;",
               f"let () = Hol2mg.export {ml_string(staged)}; print_endline \"MIZ3_PROFILE_EXPORTED\";;"]
    code = "\n".join(script) + "\n"
    write(args.out.with_suffix(".ml"), code.encode())
    session(args.host, code, args.out.with_suffix(".log"), "MIZ3_PROFILE_EXPORTED")
    with staged.open() as stream:
        meta = json.loads(stream.readline())
    if (meta["kind"], meta["profile"], meta["hol_light_commit"]) != ("meta", args.profile, commit):
        raise ValueError("typed export metadata differs from the requested context")
    staged.replace(args.out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--host", type=Path, required=True)
    p.add_argument("--hol2mg", type=Path, required=True)
    p.add_argument("--profile", required=True)
    p.add_argument("--load", action="append", help="ordered original sources instead of the default profile roots")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    for field in ("host", "hol2mg", "out"):
        setattr(args, field, getattr(args, field).resolve())
    run(args)


if __name__ == "__main__":
    main()

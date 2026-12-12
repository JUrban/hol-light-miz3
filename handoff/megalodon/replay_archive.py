#!/usr/bin/env python3
"""Capture typed Miz3 steps in a stock HOL session for a verified edition."""

import argparse
import csv
import gzip
from hashlib import md5, sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
TREE = HERE.parents[1]
sys.path.insert(0, str(TREE / "miz3"))
from run_hol_miz3 import core_loads, ml_string, runtime_snapshot, session, stage_checkout

SAVED_REFERENCE = re.compile(rb'Miz3_import_facts\.get\s+\\*"([^"\\]+)')


def index(path):
    with path.open(newline="") as stream:
        return {r["selector"]: r for r in csv.DictReader(stream, delimiter="\t")}


def prepare(args):
    reference = args.edition / "miz3-reference"
    proofs = index(reference / "source-proofs.tsv")
    placements = {r["selector"]: r for r in map(json.loads, (reference / "correspondence.jsonl").open())}
    if proofs.keys() != placements.keys():
        raise ValueError("correspondence and proof indexes disagree on selectors")

    selected = list(args.selector)
    if args.selectors:
        selected.extend(args.selectors.read_text().splitlines())
    if args.core:
        with gzip.open(HERE / "overlap-47317.tsv.gz", "rt") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["match"] == "same_site" and any(
                        part.startswith("core/") and not part.endswith("/pending_mapping")
                        for part in row["profile_name_status"].split("|")):
                    selected.append(row["selector"])
    selected = sorted(set(selected or proofs))
    for selector in selected:
        if selector not in proofs:
            raise ValueError(f"unknown selector {selector}")

    inputs = args.out / "inputs"
    inputs.mkdir(exist_ok=True)
    references = set()
    with ZipFile(args.corpus) as archive, ZipFile(reference / "original-sequents.zip") as sequents:
        rows = []
        for selector in selected:
            key = md5(selector.encode()).hexdigest()
            row, place = proofs[selector], placements[selector]
            proof = archive.read(row["proof"])
            sequent = sequents.read(key + ".sequent")
            if sha256(proof).hexdigest() != row["proof_sha256"] or place["proof_sha256"] != row["proof_sha256"]:
                raise ValueError(f"different proof bytes for {selector}")
            if sha256(sequent).hexdigest() != row["sequent_sha256"]:
                raise ValueError(f"different sequent bytes for {selector}")
            (inputs / (key + ".miz")).write_bytes(proof)
            (inputs / (key + ".sequent")).write_bytes(sequent)
            if rule := place["kernel_rule"]:
                (inputs / (key + ".rule")).write_text(rule)
            if row["presentation"].startswith("upstream-miz3"):
                (inputs / (key + ".native")).touch()
            references.update(name.decode() for name in SAVED_REFERENCE.findall(proof))
            rows.append(dict(place, **{k: row[k] for k in ("proof", "sequent_sha256")}, key=key))
        for selector in references.intersection(proofs):
            key = md5(selector.encode()).hexdigest()
            sequent = sequents.read(key + ".sequent")
            if sha256(sequent).hexdigest() != proofs[selector]["sequent_sha256"]:
                raise ValueError(f"different archived reference sequent for {selector}")
            (inputs / (key + ".sequent")).write_bytes(sequent)
    (inputs / "references.txt").write_text("\n".join(sorted(references)) + "\n")
    (inputs / "selectors.txt").write_text("\n".join(selected) + "\n")
    (args.out / "inputs.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
    return inputs, rows


def run(args):
    args.out.mkdir(parents=True, exist_ok=True)
    reference = args.edition / "miz3-reference"
    pin = (reference / "revision.txt").read_text().strip()
    host_pin = subprocess.check_output(["git", "-C", args.host, "rev-parse", "HEAD"], text=True).strip()
    if host_pin != pin:
        raise ValueError(f"HOL host is {host_pin}, edition requires {pin}")
    inputs, rows = prepare(args)
    if args.prepare_only:
        return

    outputs = args.out / "traces"
    outputs.mkdir(exist_ok=True)
    capture = ml_string(HERE / "capture.ml")
    host = args.out / "hol"
    if not host.exists():
        host.mkdir()
        files = {r["file"] for r in rows}
        locals_ = [(r["file"], r["original"][0]) for r in rows if r["kind"] == "local proof"]
        stage_checkout(args.host, host, runtime_snapshot(TREE), observed=args.source_scope,
                       local_sites=locals_, core_files=files.intersection(core_loads(args.host)))
    code = ["use_file_raise_failure := true;;", 'needs "miz3/miz3_inline.ml";;', f"loadt {capture};;"]
    prereqs = reference / "prerequisites"
    if (prereqs / "by-binding.tsv").exists():
        code.append(f"Miz3_inline.use_prerequisites {ml_string(prereqs)};;")
    code.extend(f"needs {ml_string(path)};;" for path in args.load)
    if args.source_scope:
        code.append(f"Miz3_sketch_capture.register_references {ml_string(inputs)} (Miz3_binding_log.bindings ());;")
    scope = " ~at:Miz3_source_scope.at_reader" if args.source_scope else ""
    code.append(f"let () = Miz3_sketch_capture.capture{scope} ~prepare:(!Miz3_inline.before_proof) "
                f"~input:{ml_string(inputs)} ~output:{ml_string(outputs)} "
                f"~jobs:{args.jobs} ~seconds:{args.seconds} (); print_endline \"MIZ3_SKETCH_COMPLETE\";;")
    text = "\n".join(code) + "\n"
    (args.out / "replay.ml").write_text(text)
    session(host, text, args.out / "replay.log", "MIZ3_SKETCH_COMPLETE")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition", type=Path, default=TREE)
    p.add_argument("--host", type=Path, required=True, help="built stock HOL checkout at the edition's source revision")
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--selector", action="append", default=[])
    p.add_argument("--selectors", type=Path)
    p.add_argument("--core", action="store_true", help="select the published edition 47,317 Core same-site matches")
    p.add_argument("--load", action="append", default=[], help="ordered original development files")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--seconds", type=int, default=30)
    p.add_argument("--source-scope", action="store_true", help="restore historical parser and tactic bindings")
    p.add_argument("--prepare-only", action="store_true")
    args = p.parse_args()
    for field in ("edition", "host", "corpus", "out"):
        setattr(args, field, getattr(args, field).resolve())
    if args.jobs < 1 or args.seconds < 1:
        p.error("--jobs and --seconds must be positive")
    run(args)


if __name__ == "__main__":
    main()

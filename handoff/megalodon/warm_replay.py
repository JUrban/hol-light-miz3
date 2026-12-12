#!/usr/bin/env python3
"""Replay archived Miz3 selectors in private forks of one observed HOL bootstrap."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys
from threading import Event, Thread
import time
from zipfile import ZipFile

from render_edition import TYPED_SOURCE, digest, jsonl, read_lines, revision, write
from replay_archive import TREE, freeze_reader
from run_hol_miz3 import core_loads, ml_string
from hol_miz3_worker import WarmHOL


PRIORITY = ("Multivariate/vectors.ml", "Multivariate/metric.ml", "Multivariate/topology.ml",
            "Library/card.ml", "Library/ringtheory.ml", "Multivariate/realanalysis.ml")


def archive_profiles(corpus, rows):
    paths = {r["proof"].rsplit("/proofs/", 1)[0] + "/profile.json" for r in rows}
    with ZipFile(corpus) as archive:
        present = set(archive.namelist())
        return {path: json.loads(archive.read(path)) for path in paths.intersection(present)}


def plan(args, rows):
    meta = archive_profiles(args.corpus, rows)
    core = set(core_loads(args.host))
    groups = defaultdict(list)
    for row in rows:
        source = row["file"]
        evidence = row["proof"].rsplit("/proofs/", 1)[0] + "/profile.json"
        info = meta.get(evidence, {})
        roots = info.get("roots") or [source]
        shared = info.get("shared_needs_in_order") or ([info["shared_first_need"]] if info.get("shared_first_need") else [])
        private = tuple(info.get("private_module_sources") or ())
        ordered = tuple(name for name in dict.fromkeys(shared + roots) if name not in core)
        if source in core:
            ordered, private = (), ()
        if any(Path(name).is_absolute() or ".." in Path(name).parts for name in ordered + private):
            raise ValueError(f"invalid path in {evidence}")
        groups[ordered, private].append(dict(row, profile_receipt=evidence if info else None))
    # Give the first Core fork and main developments their turn immediately.
    # The next contexts are ordered by the amount of checked source they cover.
    def rank(job):
        (roots, _), selected = job
        priorities = [PRIORITY.index(r["file"]) for r in selected if r["file"] in PRIORITY]
        return (0 if not roots else 1, min(priorities, default=len(PRIORITY)), -len(selected), roots)
    return sorted(groups.items(), key=rank)


def descendants(pid):
    proc = Path("/proc", str(pid))
    try:
        children = (proc / "task" / str(pid) / "children").read_text().split()
        rss = re.search(r"(?m)^VmRSS:\s+(\d+)", (proc / "status").read_text())
        own = int(rss[1]) if rss else 0
    except (FileNotFoundError, ProcessLookupError):
        return 0, 0
    reports = [descendants(child) for child in children]
    return max([own, *(peak for peak, _ in reports)]), own + sum(total for _, total in reports)


def measure(pid, stopped, target):
    max_process = max_total = samples = 0
    while not stopped.is_set():
        process, total = descendants(pid)
        max_process, max_total = max(max_process, process), max(max_total, total)
        samples += 1
        if samples % 10 == 1:
            stats = dict(samples=samples, max_process_rss_kib=max_process, max_summed_rss_kib=max_total)
            write(target, (json.dumps(stats) + "\n").encode())
        stopped.wait(1)
    stats = dict(samples=samples, max_process_rss_kib=max_process, max_summed_rss_kib=max_total)
    write(target, (json.dumps(stats) + "\n").encode())


def first_failure(log):
    if not log.exists():
        return "HOL worker exited before logging its source load"
    lines = log.read_text(errors="replace").splitlines()
    for line in reversed(lines):
        if line.startswith(("Exception:", "Error:", "Failure(", "Sys_error(", "Error in included file")):
            return line
    return "HOL worker exited before its completion marker"


def ml_list(items):
    return "[" + ";".join(map(ml_string, items)) + "]"


def run(args):
    source_pin = (args.edition / "miz3-reference/revision.txt").read_text().strip()
    if revision(args.host) != source_pin:
        raise ValueError(f"HOL host must match {source_pin}")
    outputs = args.out / "traces"
    inputs = args.out / "inputs"
    outputs.mkdir(exist_ok=True)
    seed = {r["key"]: r for r in read_lines(args.out / "inputs.jsonl")}
    if args.only:
        wanted = set(args.only)
        seed = {k: r for k, r in seed.items() if r["file"] in wanted}
    groups = plan(args, seed.values())

    def completed(row):
        stem = outputs / row["key"]
        receipt = stem.with_suffix(".tsv")
        if not stem.with_suffix(".json").is_file() or not receipt.is_file():
            return False
        selector, status, _ = receipt.read_text().split("\t", 2)
        return selector == row["selector"] and status in TYPED_SOURCE

    if all(completed(row) for row in seed.values()):
        return
    bootstrap_files = set(core_loads(args.host))
    reader, runtime = freeze_reader(args.out)
    from hashlib import sha256
    contexts = []
    for group, rows in groups:
        roots, private = group
        key = sha256(json.dumps(group).encode()).hexdigest()[:16]
        contexts.append(dict(key=key, roots=roots, private=private, rows=rows))
    jsonl(args.out / "contexts.jsonl", (dict(key=c["key"], roots=c["roots"], private=c["private"],
          selectors=len(c["rows"])) for c in contexts))
    jsonl(args.out / "context-membership.jsonl", (dict(selector=r["selector"], context=c["key"],
          profile_receipt=r["profile_receipt"]) for c in contexts for r in c["rows"]))

    prereqs = args.edition / "miz3-reference/prerequisites"
    capture = ml_string(reader / "capture.ml")
    setup = [ 'needs "miz3/miz3_inline.ml";;', f"loadt {capture};;" ]
    if (prereqs / "by-binding.tsv").exists():
        setup.append(f"Miz3_inline.use_prerequisites {ml_string(prereqs)};;")
    setup.append("let miz3_sketch_original_at id f =\n"
                 "  if Hashtbl.mem Miz3_source_scope.saved id then Miz3_source_scope.at_reader id f\n"
                 "  else failwith (\"missing original source scope for \" ^ id);;")
    bootstrap_sites = [(r["file"], r["original"][0]) for r in seed.values()
                       if r["kind"] == "local proof" and r["file"] in bootstrap_files]
    server = WarmHOL(args.host, args.out, True, runtime=runtime, preparation="\n".join(setup),
                     core_files=sorted(bootstrap_files), local_sites=bootstrap_sites)
    stopped = Event()
    sampler = Thread(target=measure, args=(server.process.pid, stopped, args.out / "memory.json"), daemon=True)
    sampler.start()

    def process(context):
        key, roots, private, rows = (context[k] for k in ("key", "roots", "private", "rows"))
        remaining = [row for row in rows if not completed(row)]
        if not remaining:
            return
        work = args.out / "contexts" / key
        work.mkdir(parents=True, exist_ok=True)
        selectors = work / "selectors.txt"
        write(selectors, "".join(r["selector"] + "\n" for r in remaining).encode())
        sites = [(r["file"], r["original"][0]) for r in remaining if r["kind"] == "local proof" and r["file"] not in bootstrap_files]
        local_setup = ";".join(f"({ml_string(file)},{offset})" for file, offset in sorted(sites))
        statements = [f"Miz3_binding_log.local_sites := [{local_setup}];;"]
        if private:
            statements.extend(['needs "miz3/miz3_private_modules.ml";;',
                               f"Miz3_private_modules.observe !hol_dir {ml_list(private)};;"])
        statements.extend(f"needs {ml_string(name)};;" for name in roots)
        ready = work / "loaded.ok"
        ready.unlink(missing_ok=True)
        statements.append(f"close_out (open_out {ml_string(ready)});;")
        statements.append(f"Miz3_sketch_capture.register_references {ml_string(inputs)} (Miz3_binding_log.bindings ());;")
        if args.hol2mg and (args.only or set(roots).intersection(PRIORITY)):
            export_source = args.hol2mg / "hol_export/export.ml"
            export_target = work / "hol2mg-source.jsonl"
            export_pending = export_target.with_suffix(".jsonl.partial")
            statements.extend([f"Unix.putenv \"HOL2MG_PROFILE\" {ml_string(key)};;",
                               f"Unix.putenv \"HOL2MG_HOL_COMMIT\" {ml_string(source_pin)};;",
                               f"loadt {ml_string(export_source)};;",
                               f"let () = Hol2mg.export {ml_string(export_pending)}; "
                               f"Sys.rename {ml_string(export_pending)} {ml_string(export_target)};;"])
        at = " ~at:miz3_sketch_original_at" if not args.final_context else ""
        skeleton = " ~read_skeleton:true" if args.skeleton else ""
        statements.append(f"Miz3_sketch_capture.capture{at}{skeleton} ~prepare:(!Miz3_inline.before_proof) "
                          f"~selectors:{ml_string(selectors)} ~input:{ml_string(inputs)} ~output:{ml_string(outputs)} "
                          f"~jobs:{args.proof_jobs} ~seconds:{args.proof_seconds} ~skeleton_batch:{args.skeleton_batch} ();;")
        stamp = time.monotonic()
        ok = server.wait(server.start(work, "\n".join(statements), "read"), loading=ready, load_seconds=args.load_seconds)
        status = "completed" if ok else "source_load_failure"
        diagnostic = "" if ok else first_failure(work / "read.log")
        if not ok and (work / "read.timeout").exists():
            diagnostic = f"ordered HOL load exceeded {args.load_seconds} s"
        for row in remaining:
            receipt = outputs / (row["key"] + ".tsv")
            if not receipt.exists():
                message = diagnostic or "reader returned without a selector receipt"
                write(receipt, ("\t".join([row["selector"], status, message.replace("\t", " ")]) + "\n").encode())
        captured = sum(completed(row) for row in remaining)
        report = dict(roots=roots, private=private, checked=captured, requested=len(remaining), status=status,
                      diagnostic=diagnostic, elapsed_seconds=round(time.monotonic() - stamp, 3),
                      command=str(work / "read.ml"), log=str(work / "read.log"),
                      source_file_sha256={f: digest(args.host / f) for f in roots if (args.host / f).is_file()})
        write(work / "result.json", (json.dumps(report) + "\n").encode())
        print(f"{key} {captured}/{len(remaining)} {status} {','.join(roots) or 'core'}", flush=True)

    try:
        with ThreadPoolExecutor(max_workers=args.context_jobs) as pool:
            list(pool.map(process, contexts))
    finally:
        stopped.set()
        sampler.join()
        server.close()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition", type=Path, default=TREE)
    p.add_argument("--host", type=Path, required=True)
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True, help="directory staged by replay_archive.py --prepare-only")
    p.add_argument("--hol2mg", type=Path, help="export typed profiles for selected files or major developments")
    p.add_argument("--only", action="append", help="source files to replay now")
    p.add_argument("--context-jobs", type=int, default=3)
    p.add_argument("--proof-jobs", type=int, default=1)
    p.add_argument("--proof-seconds", type=int, default=15)
    p.add_argument("--load-seconds", type=int, default=900)
    p.add_argument("--final-context", action="store_true", help="read in the context after the ordered load completes")
    p.add_argument("--skeleton", action="store_true", help="reuse archive checks for resolved native skeletons")
    p.add_argument("--skeleton-batch", type=int, default=1, help="maximum skeleton statements per isolated worker")
    args = p.parse_args()
    for field in ("edition", "host", "corpus", "out", "hol2mg"):
        value = getattr(args, field)
        if value:
            setattr(args, field, value.resolve())
    if min(args.context_jobs, args.proof_jobs, args.proof_seconds, args.load_seconds, args.skeleton_batch) < 1:
        p.error("worker counts and time limits must be positive")
    run(args)


if __name__ == "__main__":
    main()

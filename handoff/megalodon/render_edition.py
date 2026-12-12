#!/usr/bin/env python3
"""Translate typed Miz3 traces, check the Megalodon shards and write an edition ledger."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import fcntl
import gzip
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time

from measure_overlap import serialize_core
from archive_terms import TypedSequent


HERE = Path(__file__).resolve().parent
TREE = HERE.parents[1]
PUBLIC = {"exact_native", "native_reuse", "transport_required", "generalization_required"}
NATIVES = ("prelude", "finseq", "order", "logic")
PIN = "4866a2b15988c1b278cb56b396b83997fe839b7b"
CHECKER_PIN = "e0fba57e1b7bcfb651536348ce962c3f47d33ec6"
CHECKER_MEMORY_GB = 2
TYPED_SOURCE = {"checked", "archive_checked"}
SOURCE_AUTHORITY = {"checked": 3, "archive_checked": 2, "pending": 0}


def read_lines(path):
    with path.open() as stream:
        return [json.loads(line) for line in stream]


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_bytes(data)
    tmp.replace(path)


def jsonl(path, lines):
    write(path, "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in lines).encode())


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def revision(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()


def apply_translator_patch(hol2mg, patch, active):
    command = ["git", "apply", "--unidiff-zero"]
    checked = subprocess.run([*command, "--reverse", "--check", "-"], cwd=hol2mg, input=patch,
                             capture_output=True)
    if checked.returncode:
        applies = subprocess.run([*command, "--check", "-"], cwd=hol2mg, input=patch, capture_output=True)
        previous = active.read_bytes() if applies.returncode and active.is_file() else None
        if previous is not None:
            subprocess.run([*command, "--reverse", "-"], cwd=hol2mg, input=previous, check=True)
        try:
            subprocess.run([*command, "-"], cwd=hol2mg, input=patch, check=True)
        except subprocess.CalledProcessError:
            if previous is not None:
                subprocess.run([*command, "-"], cwd=hol2mg, input=previous, check=True)
            raise
    write(active, patch)


def build(hol2mg):
    if revision(hol2mg) != PIN:
        raise ValueError(f"hol2mg must be at {PIN}")
    patch = (HERE / "hol2mg.patch").read_bytes()
    source = (HERE / "sketch.ml").read_bytes()
    renderer_hash, patch_hash = sha256(source).hexdigest(), sha256(patch).hexdigest()
    git_dir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"], cwd=hol2mg, text=True).strip()
    builds = Path(git_dir) / "miz3-sketch-builds"
    builds.mkdir(exist_ok=True)
    binary = builds / (renderer_hash + "-" + patch_hash)
    with (builds / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not binary.is_file():
            apply_translator_patch(hol2mg, patch, builds / "active.patch")
            target = hol2mg / "lib/sketch.ml"
            if not target.exists() or target.read_bytes() != source:
                write(target, source)
            subprocess.run(["make", "--no-print-directory"], cwd=hol2mg, check=True)
            temp = binary.with_suffix(".tmp")
            shutil.copy2(hol2mg / "bin/hol2mg", temp)
            temp.replace(binary)
    return binary, {"exporter_commit": revision(TREE), "renderer_sha256": renderer_hash,
                    "translator_patch_sha256": patch_hash, "translator_binary_sha256": digest(binary)}


def exact_candidates(profile, manifest):
    by_name = {r["name"]: r for r in manifest["items"] if r["status"] in PUBLIC}
    with gzip.open(HERE / "overlap-47317.tsv.gz", "rt") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["match"] != "same_site":
                continue
            for candidate in row["profile_name_status"].split("|"):
                label, name, status = candidate.split("/", 2)
                if label != profile or status not in PUBLIC:
                    continue
                target = by_name[name]
                _, path, line, _, _, _ = row["selector"].split(":", 5)
                if (target["src_file"], target["src_line"], target["hash"]) != (path, int(line), row["hol2mg_md5"]):
                    raise ValueError(f"target statement identity differs at {row['selector']}")
                yield row["selector"], target


def choose_name(selector, key, occupied):
    source = selector.split(":")[4]
    name = re.sub(r"[^a-zA-Z0-9_']", "_", source).strip("_")
    if not name or not name[0].isalpha():
        name = f"theorem_{name}"
    proposed = f"{name}_miz3_{key[:8]}"
    if proposed in occupied:
        proposed = f"{name}_miz3_{key}"
    occupied.add(proposed)
    return proposed


def read_source_receipt(folder, row):
    source = folder / "traces" / (row["key"] + ".json")
    receipt = source.with_suffix(".tsv")
    if not receipt.is_file():
        return {"status": "pending", "diagnostic": ""}
    data = receipt.read_bytes()
    selector, status, message = data.decode().rstrip("\r\n").split("\t", 2)
    if selector != row["selector"]:
        raise ValueError(f"receipt has different selector from {row['selector']}")
    if status in TYPED_SOURCE and not source.is_file():
        raise ValueError(f"checked source receipt is missing its typed trace at {selector}")
    return {"status": status, "diagnostic": message, "receipt_sha256": sha256(data).hexdigest()}


def index_inputs(inputs, candidates, allow_fallback, raw_sequents, selectors, allow_variants, loaded_source):
    occupied = {r["name"] for r in candidates.values()}
    selected, all_inputs, planned = {}, {}, {}
    for folder in inputs:
        for row in read_lines(folder / "inputs.jsonl"):
            if selectors is not None and row["selector"] not in selectors:
                continue
            if not loaded_source(row["file"]):
                continue
            key = row["key"]
            row["source_replay"] = read_source_receipt(folder, row)
            if key in selected:
                old, _ = selected[key]
                if any(old[k] != row[k] for k in ("selector", "proof_sha256", "sequent_sha256")):
                    raise ValueError(f"conflicting input editions for {row['selector']}")
                strength = SOURCE_AUTHORITY.get(row["source_replay"]["status"], 1)
                previous = SOURCE_AUTHORITY.get(old["source_replay"]["status"], 1)
                if strength < previous:
                    continue
            selected[key] = row, folder

    for key, (row, folder) in selected.items():
        candidate = candidates.get(row["selector"])
        row["target_reference"] = None if candidate is None else {
            k: candidate.get(k) for k in ("name", "hash", "status", "statement", "cert_status", "natively_proved")}
        all_inputs[key] = row
        source = folder / "traces" / (key + ".json")
        statement_only = row["source_replay"]["status"] not in TYPED_SOURCE
        if not statement_only:
            data = source.read_bytes()
            typed = json.loads(data)
            sequent_hash = sha256(serialize_core(typed)).hexdigest()
            if typed["selector"] != row["selector"] or sequent_hash != row["sequent_sha256"]:
                raise ValueError(f"typed trace does not match the edition position at {row['selector']}")
            row["source_replay"]["trace_sha256"] = sha256(data).hexdigest()
        elif allow_fallback and candidate:
            row["fallback"] = True
            continue
        elif raw_sequents is not None:
            data = (folder / "inputs" / (key + ".sequent")).read_bytes()
            if sha256(data).hexdigest() != row["sequent_sha256"]:
                raise ValueError(f"different archived sequent at {row['selector']}")
            typed = TypedSequent(data).decode()
            source = raw_sequents / (key + ".json")
            write(source, (json.dumps(dict(typed, selector=row["selector"])) + "\n").encode())
        else:
            continue
        name = candidate["name"] if candidate else choose_name(row["selector"], key, occupied)
        planned[key] = dict(key=key, selector=row["selector"], trace=str(source), name=name,
                            reference_hash="" if candidate is None else candidate["hash"],
                            statement="" if candidate is None else candidate["statement"], statement_only=statement_only)
        if candidate and allow_variants:
            planned[key]["variant_name"] = choose_name(row["selector"], key, occupied)
    return all_inputs, planned


def source_filter(host, export, pin):
    if host is None:
        return lambda _path: True
    if revision(host) != pin:
        raise ValueError(f"original source host must match {pin}")
    with export.open() as stream:
        meta = json.loads(stream.readline())
    if meta.get("hol_light_commit") != pin:
        raise ValueError(f"typed profile must match {pin}")
    loaded = {tuple(entry) for entry in meta["loaded_files"]}
    seen = {}

    def available(name):
        if name not in seen:
            path = host / name
            seen[name] = path.is_file() and (path.name, md5(path.read_bytes()).hexdigest()) in loaded
        return seen[name]

    return available


def checker_command(script, target, memory_limit):
    command = [str(script), str(target)]
    if memory_limit:
        command = ["prlimit", f"--as={memory_limit}", "--", *command]
    return command


class Checker:
    def __init__(self, path, work, prefix, executable, timeout, memory_limit=CHECKER_MEMORY_GB * 10**9):
        self.path = path
        self.work = work
        self.prefix = prefix
        self.executable = executable
        self.timeout = timeout
        self.memory_limit = memory_limit
        self.script = path / "tools/mgcheck.sh"

    def check(self, group):
        def verify(members):
            payload = self.prefix + b"\n" + b"\n".join(body for _, body in members)
            key = sha256(payload).hexdigest()
            run = self.work / key
            check = run / "result.json"
            run.mkdir(exist_ok=True, parents=True)
            target = run / "shard.mg"
            previous = json.loads(check.read_text()) if check.exists() else None
            if previous is not None and (previous["shard_sha256"] != key or not target.is_file() or digest(target) != key):
                previous = None
            if (previous is None or previous["exit_code"] == 124
                    or not previous["accepted"] and previous.get("memory_limit_bytes") != self.memory_limit):
                write(target, payload)
                cmd = checker_command(self.script, target, self.memory_limit)
                with (run / "checker.log").open("wb") as log:
                    stamp = time.monotonic()
                    proc = subprocess.run(cmd, cwd=self.path, stdout=log, stderr=subprocess.STDOUT,
                                          env=dict(os.environ, MEGALODON=str(self.executable), MGTIMEOUT=str(self.timeout)))
                elapsed = round(time.monotonic() - stamp, 3)
                log = (run / "checker.log").read_text(errors="replace")
                accepted = proc.returncode == 0 and "Everything looks good." in log
                failure = re.search(r"(?im)^(?:failure|syntax error|parse error).*", log)
                diagnostic = None if accepted else failure[0] if failure else log.strip().split("\n")[-1]
                if proc.returncode == 124:
                    diagnostic = f"Megalodon exceeded the {self.timeout} s checker limit"
                result = dict(accepted=accepted, exit_code=proc.returncode, elapsed_seconds=elapsed,
                              diagnostic=diagnostic, limit_seconds=self.timeout,
                              memory_limit_bytes=self.memory_limit,
                              log=str(run / "checker.log"), command=cmd, shard_sha256=key)
                write(check, (json.dumps(result) + "\n").encode())
            return json.loads(check.read_text())

        def split(members):
            if not members:
                return {}
            result = verify(members)
            if result["accepted"] or len(members) == 1:
                return {key: result for key, _ in members}
            offset = self.prefix.count(b"\n") + 2
            starts = []
            for _, body in members:
                starts.append(offset)
                offset += body.count(b"\n") + 1
            match = re.search(r"\bline (\d+)", result["diagnostic"] or "")
            if match:
                line = int(match[1])
                if 0 < line <= self.prefix.count(b"\n"):
                    return {key: result for key, _ in members}
                index = bisect_right(starts, line) - 1
                if 0 <= index < len(members):
                    single = verify([members[index]])
                    if not single["accepted"]:
                        return {members[index][0]: single} | split(members[:index] + members[index + 1:])
            midpoint = len(members) // 2
            return split(members[:midpoint]) | split(members[midpoint:])

        return split(group)


def run(args):
    start = time.monotonic()
    translator, exporter = build(args.hol2mg)
    checker_rev = revision(args.megalodon)
    if checker_rev != CHECKER_PIN:
        raise ValueError(f"Megalodon must be at {CHECKER_PIN}")
    config = json.loads((args.hol2mg / f"profiles/{args.profile}.json").read_text())
    public = args.hol2mg / f"generated/public/{args.profile}"
    mappings = [args.hol2mg / "mappings" / name for name in config["mappings"]]
    signature = args.hol2mg / "mglib/God1.mgs"
    checker_exe = args.megalodon / "bin/megalodon"
    export = args.export or args.hol2mg / f"generated/internal/{args.profile}.jsonl"
    manifest = json.loads((public / f"{args.profile}.manifest.json").read_text())
    candidates = dict(exact_candidates(args.profile, manifest))
    raw_sequents = args.out / "typed-sequents" if args.probe_statements else None
    selectors = None if args.selectors is None else set(args.selectors.read_text().splitlines())
    loaded_source = source_filter(args.source_host, export, config["hol_light_commit"])
    rows, planned = index_inputs(args.input, candidates, args.allow_header_fallback, raw_sequents, selectors,
                                 args.allow_signature_variants, loaded_source)
    if not rows:
        raise ValueError("no input selectors matched")
    args.out.mkdir(parents=True, exist_ok=True)
    render_dir = args.out / "rendered"
    render_index = args.out / "render-index.jsonl"
    jsonl(render_index, planned.values())
    cmd = [str(translator), "translate", "--export", str(export), "--sig", str(signature),
           "--mappings", ",".join(map(str, mappings)), "--profile", args.profile,
           "--only", "", "--sketch-index", str(render_index), "--out", str(render_dir),
           "--timeout", str(args.translate_seconds)]
    with (args.out / "render.log").open("wb") as log:
        subprocess.run(cmd, cwd=args.hol2mg, stdout=log, stderr=subprocess.STDOUT, check=True)
    generated = {r["key"]: r for r in read_lines(render_dir / "render.jsonl")}
    if generated.keys() != planned.keys():
        raise ValueError("renderer output and queue differ")
    for key, row in rows.items():
        if row.pop("fallback", False):
            ref = row["target_reference"]
            header = f"// HOL Light {row['selector']}\nTheorem {ref['name']} : {ref['statement']}.\nAdmitted.\n"
            path = render_dir / (key + ".mg")
            write(path, header.encode())
            generated[key] = dict(key=key, selector=row["selector"], file=path.name, name=ref["name"],
                                  status="header_only", statement=ref["statement"],
                                  diagnostic="native proof trace unavailable", theorem_admissions=1)

    definitions = render_dir / "_definitions.mg"
    native_modules = [args.hol2mg / f"mglib/native/{name}.mg" for name in NATIVES]
    prefix = b"".join(p.read_bytes() for p in native_modules)
    if definitions.exists():
        prefix += definitions.read_bytes()
    write(args.out / "native-context.mg", prefix)
    checker_inputs = [*native_modules, signature, args.hol2mg / "mglib/God1.index", checker_exe]
    if definitions.exists():
        checker_inputs.append(definitions)
    check_hashes = {str(path): digest(path) for path in checker_inputs}
    context_key = sha256(json.dumps(list(check_hashes.values())).encode()).hexdigest()
    memory_limit = args.check_memory_gb * 10**9
    checker = Checker(args.hol2mg, args.out / "checks" / context_key, prefix, checker_exe, args.check_seconds, memory_limit)

    drafts = defaultdict(list)
    for key, result in generated.items():
        if filename := result.get("file"):
            body = (render_dir / filename).read_bytes()
            result["fragment_sha256"] = sha256(body).hexdigest()
            drafts[rows[key]["file"]].append((key, body))
    checkable = []
    group, names = [], set()
    for _, entries in sorted(drafts.items()):
        entries.sort(key=lambda member: (rows[member[0]]["original"], rows[member[0]]["selector"]))
        for key, body in entries:
            name = generated[key]["name"]
            if len(group) == args.check_batch or name in names:
                checkable.append(group)
                group, names = [], set()
            group.append((key, body))
            names.add(name)
    if group:
        checkable.append(group)
    checked = {}
    if not args.plan_only:
        with ThreadPoolExecutor(max_workers=args.check_jobs) as executor:
            for result in executor.map(checker.check, checkable):
                checked.update(result)

    categories = Counter()
    for key, row in rows.items():
        rendered = generated.get(key)
        result = checked.get(key)
        row["translation"] = rendered
        row["megalodon"] = result
        if result is not None:
            status = "accepted_" + rendered["status"] if result["accepted"] else "target_check_failure"
        elif rendered is not None:
            status = "awaiting_checker" if rendered.get("file") else rendered["status"]
        elif row["source_replay"]["status"] in TYPED_SOURCE | {"pending"}:
            status = "awaiting_trace"
        else:
            status = row["source_replay"]["status"]
        row["status"] = status
        categories[status] += 1

    for file, entries in drafts.items():
        accepted = [body for key, body in entries if checked.get(key, {}).get("accepted")]
        if accepted:
            write(args.out / "sketches" / (file + ".mg"), b"\n".join(accepted))
    jsonl(args.out / "ledger.jsonl", rows.values())
    unique_bytes = 0
    for entries in drafts.values():
        intervals = sorted({tuple(rows[key]["original"]) for key, _ in entries
                            if rows[key]["status"] in {"accepted_structured", "accepted_direct"}})
        end = 0
        for lo, hi in intervals:
            unique_bytes += max(hi - max(lo, end), 0)
            end = max(end, hi)
    accepted_claims = [row["translation"] for row in rows.values() if row["status"] == "accepted_structured"]
    source_evidence = {}
    for folder in dict.fromkeys([*args.input, export.parent]):
        evidence = {name: digest(folder / name) for name in (
            "borrowed-checkpoint.json", "replay.ml", "export.ml", "read.ml", "source-failed", "source-first-error.txt",
            "source-returned", "resource-stop.json", "source-compatibility.json")
                    if (folder / name).is_file()}
        if evidence:
            source_evidence[str(folder)] = evidence
    payload = dict(source_commit=config["hol_light_commit"], **exporter,
                   translator_commit=PIN, checker_commit=checker_rev, profile=args.profile,
                   translator_command=cmd, translator_input_sha256=digest(export),
                   checks=check_hashes, mappings={str(path): digest(path) for path in mappings},
                   trace_input_indexes={str(path): digest(path / "inputs.jsonl") for path in args.input},
                   source_evidence=source_evidence,
                   status=dict(categories), checked_source_positions=len(rows), structural_sketches=len(accepted_claims),
                   source_replay_status=dict(Counter(r["source_replay"]["status"] for r in rows.values())),
                   steps_retained=sum(row.get("retained", 0) for row in accepted_claims),
                   steps_observed=sum(row.get("observed", 0) for row in accepted_claims),
                   local_admissions=sum(row.get("local_admissions", 0) for row in accepted_claims),
                   theorem_admissions=sum(r["translation"]["theorem_admissions"] for r in rows.values()
                                          if r["status"].startswith("accepted_")),
                   unique_original_bytes_with_proof_sketch=unique_bytes,
                   checker_memory_limit_bytes=memory_limit,
                   elapsed_seconds=round(time.monotonic() - start, 3),
                   child_peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    write(args.out / "summary.json", (json.dumps(payload, indent=2) + "\n").encode())
    print(json.dumps({"status": dict(categories), "out": str(args.out)}), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hol2mg", type=Path, required=True)
    p.add_argument("--megalodon", type=Path, required=True, help="checkout of the pinned checker")
    p.add_argument("--profile", default="core")
    p.add_argument("--export", type=Path, help="typed HOL export including profile definitions and type definitions")
    p.add_argument("--input", type=Path, required=True, action="append", help="archive replay output directory")
    p.add_argument("--selectors", type=Path, help="render only the listed source selectors")
    p.add_argument("--source-host", type=Path, help="require exact source file bytes in the typed export load receipts")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--translate-seconds", type=int, default=10,
                   help="wall-clock limit per sketch translation, in seconds")
    p.add_argument("--check-batch", type=int, default=128)
    p.add_argument("--check-jobs", type=int, default=1)
    p.add_argument("--check-seconds", type=int, default=60)
    p.add_argument("--check-memory-gb", type=int, choices=range(1, 9), default=CHECKER_MEMORY_GB,
                   help="decimal GB of virtual address space per Megalodon process")
    p.add_argument("--allow-header-fallback", action="store_true")
    p.add_argument("--allow-signature-variants", action="store_true",
                   help="use a fresh theorem name when a checked typed sequent translates to a different signature")
    p.add_argument("--probe-statements", action="store_true", help="translate raw sequents when their proof traces are unavailable")
    p.add_argument("--plan-only", action="store_true", help="write translation results without invoking Megalodon")
    args = p.parse_args()
    for field in ("hol2mg", "megalodon", "export", "source_host", "out"):
        if getattr(args, field) is not None:
            setattr(args, field, getattr(args, field).resolve())
    args.input = [path.resolve() for path in args.input]
    if args.translate_seconds < 1:
        p.error("the translation limit must be positive")
    if min(args.check_batch, args.check_jobs, args.check_seconds) < 1:
        p.error("checker batch sizes and limits must be positive")
    run(args)


if __name__ == "__main__":
    main()

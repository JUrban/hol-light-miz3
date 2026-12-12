#!/usr/bin/env python3
"""Read an original HOL file after restoring its attested dependency checkpoint."""

import argparse
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory
from threading import Event, Thread
import time

from render_edition import PIN, digest, jsonl, read_lines, revision, write
from replay_archive import freeze_reader, link_inputs, ml_string
from run_hol_miz3 import source_simplifier_setup, stage_prefixes
from miz3_dmtcp import await_file, original_identity, request_loop, send_file
from warm_replay import measure


def export_profile(args, record):
    ir = args.out / "hol2mg-source.jsonl"
    pending = ir.with_suffix(".jsonl.partial")
    profile = Path(args.load[-1] if args.load else record["entry"]).stem
    return [
        f"Unix.putenv \"HOL2MG_PROFILE\" {ml_string(profile)};;",
        f"Unix.putenv \"HOL2MG_HOL_COMMIT\" {ml_string(record['revision'])};;",
        f"loadt {ml_string(args.hol2mg / 'hol_export/export.ml')};;",
        f"let () = Hol2mg.export {ml_string(pending)}; Sys.rename {ml_string(pending)} {ml_string(ir)};;",
    ]


def stage_compatibility(repair, out, root, pin, load_files, source_files):
    receipt = out / "source-compatibility.json"
    if repair is None:
        if receipt.exists():
            raise ValueError("use separate outputs for original and compatibility contexts")
        return None
    evidence = repair.read_bytes()
    record = json.loads(evidence)
    file = record["file"]
    if file not in load_files or file not in source_files or record["source_commit"] != pin:
        raise ValueError("compatibility repair does not identify a selected pinned source load")
    original = (root / file).read_bytes()
    if sha256(original).hexdigest() != record["original_sha256"]:
        raise ValueError("compatibility repair does not match the original source bytes")
    repaired = bytearray(original)
    end = 0
    for edit in record["edits"]:
        lo, hi = edit["range"]
        before, after = edit["original"].encode(), edit["replacement"].encode()
        if not (end <= lo < hi <= len(original) and original[lo:hi] == before
                and len(after) == len(before) and after.count(b"\n") == before.count(b"\n")):
            raise ValueError(f"compatibility repair changes original source offsets at byte {lo}")
        repaired[lo:hi] = after
        end = hi
    if sha256(repaired).hexdigest() != record["repaired_sha256"]:
        raise ValueError("compatibility repair digest mismatch")
    if receipt.is_file() and receipt.read_bytes() != evidence:
        raise ValueError("output already records different compatibility edits")
    shadow = out / "compatibility-source"
    if shadow.exists():
        if (shadow / file).read_bytes() != repaired:
            raise ValueError("staged compatibility source differs from its receipt")
    else:
        with TemporaryDirectory(dir=out, prefix="compatibility-") as temporary:
            pending = Path(temporary) / "source"
            pending.mkdir()
            for entry in root.iterdir():
                (pending / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
            stage_prefixes(pending, {file: bytes(repaired)})
            pending.rename(shadow)
    write(receipt, evidence)
    return shadow


def setup(args, record, runtime, source_root=None):
    reader, _ = runtime
    source = record["entry"]
    inputs = args.input / "inputs"
    source_files = set(args.source_file or [source])
    rows = [r for r in read_lines(args.input / "inputs.jsonl") if r["file"] in source_files]
    if args.selectors:
        selected = set(args.selectors.read_text().splitlines())
        rows = [r for r in rows if r["selector"] in selected]
        if selected != {r["selector"] for r in rows}:
            raise ValueError(f"requested selector is outside the selected source files for {source}")
    if not rows:
        raise ValueError(f"no checked source positions at {source}")
    args.out.mkdir(parents=True, exist_ok=True)
    link_inputs(args.input, args.out)
    traces = args.out / "traces"
    traces.mkdir(exist_ok=True)
    jsonl(args.out / "inputs.jsonl", rows)
    selectors = args.out / "selectors.txt"
    write(selectors, "".join(r["selector"] + "\n" for r in rows).encode())
    sites = ";".join(f"({ml_string(r['file'])},{r['original'][0]})" for r in rows if r["kind"] == "local proof")
    scratch = args.out / "scratch"
    scratch.mkdir(exist_ok=True)
    statements = []
    if source_root is not None:
        location = ml_string(source_root)
        statements += [f"Sys.chdir {location};;", f"hol_dir := {location};;",
                       f"Unix.putenv \"HOLLIGHT_DIR\" {location};;"]
    statements += [
        "use_file_raise_failure := true;;",
        f"temp_path := {ml_string(scratch)};;",
        f"Unix.putenv \"TMPDIR\" {ml_string(scratch)};;",
        f"load_path := {ml_string(reader)} :: !load_path;;",
        'needs "miz3/miz3_binding_log.ml";;',
        'needs "miz3/miz3_source_scope.ml";;',
        'needs "miz3/miz3_parse_scope.ml";;',
        'Miz3_binding_log.install !hol_dir;;',
        'Miz3_source_scope.install ();;',
        'Miz3_source_scope.track_syntax (fun () -> let syntax=Miz3_parse_scope.snapshot () in fun () -> Miz3_parse_scope.enter syntax);;',
        source_simplifier_setup(runtime[1]),
        f"Miz3_binding_log.local_sites := [{sites}];;",
        'needs "miz3/miz3_inline.ml";;',
        f"loadt {ml_string(reader / 'capture.ml')};;",
        f"Miz3_inline.use_prerequisites {ml_string(args.edition / 'miz3-reference/prerequisites')};;",
    ]
    loads = [f"needs {ml_string(path)}" for path in (args.load or [source])]
    loads.append(f"close_out (open_out {ml_string(args.out / 'source-returned')})")
    source_failed = ml_string(args.out / "source-failed")
    if args.capture_partial:
        statements.append(f"let () = try {'; '.join(loads)} with error -> "
                          f'Miz3_hol_jobs.write {source_failed} (Printexc.to_string error ^ "\\n");;')
    else:
        statements += [load + ";;" for load in loads]
    statements.append(f"Miz3_sketch_capture.register_references {ml_string(inputs)} (Miz3_binding_log.bindings ());;")
    if args.hol2mg:
        statements += export_profile(args, record)
    availability = ""
    if args.capture_partial:
        files = ";".join(map(ml_string, sorted(source_files)))
        statements.append(f"""let sketch_position id = match String.split_on_char ':' id with
  | _::file::line::_ -> Option.map (fun number -> (file,number)) (int_of_string_opt line)
  | _ -> None;;
let sketch_reached = Hashtbl.create 32;;
List.iter (fun (id,_) -> match sketch_position id with
  | Some(file,line) ->
      let prior = Option.value (Hashtbl.find_opt sketch_reached file) ~default:0 in
      Hashtbl.replace sketch_reached file (max prior line)
  | None -> ()) (Miz3_binding_log.bindings ());;
let sketch_loaded = List.filter (fun file ->
  let source = Filename.concat !hol_dir file in
  List.mem (Filename.basename file,Digest.file source) !loaded_files) [{files}];;
let sketch_unavailable id =
  if Hashtbl.mem Miz3_source_scope.saved id || not (Sys.file_exists {source_failed}) then None
  else match sketch_position id with
  | Some(file,line) when not (List.mem file sketch_loaded) &&
      line > Option.value (Hashtbl.find_opt sketch_reached file) ~default:0 ->
      Some (Miz3_hol_recheck.read {source_failed})
  | _ -> None;;""")
        availability = "~source_missing:sketch_unavailable "
    statements += [
        'let sketch_at id f = if Hashtbl.mem Miz3_source_scope.saved id then Miz3_source_scope.at_reader id f\n'
        '  else failwith ("missing original source scope for " ^ id);;',
        f"Miz3_sketch_capture.capture ~at:sketch_at ~prepare:(!Miz3_inline.before_proof) "
        f"{availability}"
        f"~selectors:{ml_string(selectors)} ~input:{ml_string(inputs)} ~output:{ml_string(traces)} "
        f"~jobs:{args.jobs} ~seconds:{args.proof_seconds} ~read_skeleton:{str(args.skeleton).lower()} "
        f"~skeleton_batch:{args.skeleton_batch} ();;",
    ]
    script = args.out / "replay.ml"
    write(script, ("\n".join(statements) + "\n").encode())
    return script


def checkpoint_chain(receipt):
    seen = set()
    while True:
        if receipt in seen:
            raise ValueError(f"cycle in checkpoint receipts at {receipt}")
        seen.add(receipt)
        record = json.loads(receipt.read_text())
        image = receipt.parent / record["image"]
        if image.parent != receipt.parent or image.stat().st_size != record["bytes"]:
            raise ValueError(f"different image for {receipt}")
        if "identity" in record:
            return receipt.parent, record["identity"]
        parent = Path(record["ancestor_receipt"])
        if digest(parent) != record["ancestor_sha256"]:
            raise ValueError(f"different ancestor for {receipt}")
        receipt = parent


def open_dispatcher(dmtcp, image, root, environment, checkpoint, work, resumed, log):
    initial = checkpoint / "request.ml"
    if initial.exists():
        raise ValueError("checkpoint has a pending dispatcher request")
    for attempt in range(3):
        process = subprocess.Popen([dmtcp, "--new-coordinator", "--coord-port", "0",
                                    "--ckptdir", work, image], cwd=root, env=environment,
                                   stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            # The saved image watches this one fixed path. Hand it off
            # immediately and keep the new coordinator in our directory.
            send_file(work / "handoff.ml", request_loop(work, resumed))
            (work / "handoff.ml").replace(initial)
            await_file(resumed, process, timeout=180)
            (checkpoint / "active.ml").replace(work / "bootstrap-command.ml")
            return process
        except BaseException as error:
            result = process.poll()
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            transient = isinstance(error, RuntimeError) and result in (-signal.SIGSEGV, -signal.SIGBUS)
            if not transient or resumed.exists() or attempt == 2:
                raise
            log.write(f"DMTCP restart {attempt + 1} exited with code {result}; retrying before source loads.\n".encode())
            log.flush()
        finally:
            initial.unlink(missing_ok=True)


def run(args):
    receipt = args.checkpoint / "derived.json"
    record = json.loads(receipt.read_text())
    image = args.checkpoint / record["image"]
    origin, identity = checkpoint_chain(receipt)
    source = record["entry"]
    root = Path(record["root"])
    if args.load and not args.export_loaded and source not in args.load and not args.source_file:
        raise ValueError(f"select proof source files when the loader sequence omits {source}")
    pin = (args.edition / "miz3-reference/revision.txt").read_text().strip()
    if record["revision"] != pin or identity["revision"] != pin or revision(root) != pin or not record.get("own_dispatcher"):
        raise ValueError("checkpoint is outside the pinned edition or has no independent dispatcher")
    if args.needs != record["needs"]:
        raise ValueError("checkpoint does not have the requested ordered dependency loads")
    original = (root / source).read_bytes()
    driver_hash = sha256(original).hexdigest()
    for path in dict.fromkeys([source, *record["needs"], *args.source_file, *args.load]):
        if Path(path).is_absolute() or ".." in Path(path).parts:
            raise ValueError(f"invalid pinned source path {path}")
        pinned = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{path}"])
        if pinned != (root / path).read_bytes():
            raise ValueError(f"different source bytes at {path}")
    loaded = set((args.checkpoint / "loaded-files.txt").read_text().splitlines())
    if any(Path(path).name not in loaded for path in record["needs"]):
        raise ValueError("checkpoint does not contain every recorded dependency")
    if "loader_prefix_sha256" in record:
        prefix = (args.checkpoint / "original-loader-prefix.ml").read_bytes()
        if ((len(prefix), sha256(prefix).hexdigest()) != (record["loader_prefix_bytes"], record["loader_prefix_sha256"])
                or not original.startswith(prefix) or driver_hash != record["original_driver_sha256"]):
            raise ValueError("checkpoint driver prefix differs from the original source")
    if args.hol2mg and revision(args.hol2mg) != PIN:
        raise ValueError("typed profile exporter must match its pinned revision")
    args.out.mkdir(parents=True, exist_ok=True)
    work = args.out / "dispatcher"
    work.mkdir(exist_ok=True)
    (work / "tmp").mkdir(exist_ok=True)
    scratch = args.out / "scratch"
    scratch.mkdir(exist_ok=True)
    reader = None
    if args.export_loaded:
        script = args.out / "export.ml"
        statements = ["use_file_raise_failure := true;;",
                      f"temp_path := {ml_string(scratch)};;",
                      f"Unix.putenv \"TMPDIR\" {ml_string(scratch)};;"]
        statements += [f"needs {ml_string(path)};;" for path in args.load]
        statements += export_profile(args, record)
        write(script, ("\n".join(statements) + "\n").encode())
    else:
        runtime = freeze_reader(args.out)
        reader = str(runtime[0])
        shadow = stage_compatibility(args.compatibility_repairs, args.out, root, pin,
                                     args.load or [source], args.source_file or [source])
        script = setup(args, record, runtime, shadow)
    write(args.out / "borrowed-checkpoint.json", (json.dumps(dict(
        path=str(args.checkpoint), receipt_sha256=digest(receipt), driver_sha256=driver_hash,
        needs=record["needs"], source_files=args.source_file or [source], additional_loads=args.load,
        capture_partial=args.capture_partial, image_bytes=record["bytes"], reader=reader), indent=2) + "\n").encode())

    binary_dir = origin.parent.parent / "tool/bin"
    if os.environ.get("HOME") != identity["environment"].get("HOME"):
        raise ValueError("checkpoint was saved under a different home directory")
    actual = original_identity(root, identity["needs"], identity["environment"], binary_dir / "dmtcp_launch",
                               identity["preparation"], startup_snapshot=args.startup)
    actual["bootstrap_version"] = identity["bootstrap_version"]
    if "tracked_sources_sha256" in identity:
        sources = subprocess.check_output(["git", "ls-files", "*.ml", "*.hl"], cwd=root)
        actual["tracked_sources_sha256"] = sha256(sources).hexdigest()
    if actual != identity:
        raise ValueError("ordinary checkpoint startup differs from its capture")
    environment = dict(identity["environment"], DMTCP_TMPDIR=str(work / "tmp"), TMPDIR=str(scratch),
                       HOLLIGHT_DIR=str(root), HOLLIGHT_USE_MODULE="0", MIZ3_BATCH="1")
    dmtcp = binary_dir / "dmtcp_restart"
    ready, failed = (args.out / name for name in ("replay.ok", "replay.failed"))
    resumed = work / "resumed"
    for path in (ready, failed, resumed, work / "request.ml", args.out / "source-returned", args.out / "source-failed"):
        path.unlink(missing_ok=True)
    control = work / "request.ml"
    process = None
    stopped = Event()
    sampler = None
    with (args.out / "replay.log").open("wb") as log:
        try:
            with (args.checkpoint / "context.lock").open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                process = open_dispatcher(dmtcp, image, root, environment,
                                          args.checkpoint, work, resumed, log)
            sampler = Thread(target=measure, args=(process.pid, stopped, args.out / "memory.json"), daemon=True)
            sampler.start()
            send_file(control, f'let () = try loadt {ml_string(script)}; flush_all (); close_out (open_out {ml_string(ready)}) '
                               f'with error -> prerr_endline (Printexc.to_string error); flush_all (); '
                               f'close_out (open_out {ml_string(failed)});;')
            limit = time.monotonic() + args.seconds
            while not ready.exists() and not failed.exists() and process.poll() is None and time.monotonic() < limit:
                time.sleep(0.25)
            if not ready.exists():
                result = process.poll()
                if failed.exists():
                    reason = "HOL reported a source error"
                elif result is not None:
                    reason = f"restored HOL exited with code {result} before returning"
                else:
                    reason = f"restored HOL exceeded {args.seconds} seconds"
                raise RuntimeError(f"{reason} for {source}. See {log.name}")
        finally:
            stopped.set()
            if sampler is not None:
                sampler.join()
            if process is not None and process.poll() is None:
                if ready.exists() or failed.exists():
                    send_file(control, "Stdlib.exit 0;;")
                    try:
                        process.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        pass
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint", type=Path, required=True)
    p.add_argument("--startup", type=Path, required=True)
    p.add_argument("--edition", type=Path, required=True)
    p.add_argument("--input", type=Path)
    p.add_argument("--source-file", action="append", default=[], help="select a source file loaded by the original entry driver")
    p.add_argument("--load", action="append", default=[], help="extend the restored context with original files in order")
    p.add_argument("--selectors", type=Path, help="restrict reader replay to the given original selectors")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--hol2mg", type=Path)
    p.add_argument("--needs", action="append", required=True)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--proof-seconds", type=int, default=20)
    p.add_argument("--seconds", type=int, default=5400)
    p.add_argument("--skeleton", action="store_true")
    p.add_argument("--skeleton-batch", type=int, default=1, help="maximum skeleton statements per isolated worker")
    p.add_argument("--capture-partial", action="store_true", help="capture source scopes already observed when a later original load fails")
    p.add_argument("--compatibility-repairs", type=Path, help="replay archived compatibility edits in a private source overlay")
    p.add_argument("--export-loaded", action="store_true", help="export the context saved in the checkpoint")
    args = p.parse_args()
    if min(args.jobs, args.proof_seconds, args.seconds, args.skeleton_batch) < 1:
        p.error("worker counts and time limits must be positive")
    if args.export_loaded and not args.hol2mg:
        p.error("--export-loaded requires --hol2mg")
    if args.export_loaded and args.capture_partial:
        p.error("--capture-partial requires native replay")
    if args.export_loaded and args.compatibility_repairs:
        p.error("--compatibility-repairs requires native replay")
    if not args.export_loaded and not args.input:
        p.error("native replay requires --input")
    for field in ("checkpoint", "startup", "edition", "input", "out", "hol2mg", "selectors", "compatibility_repairs"):
        value = getattr(args, field)
        if value is not None:
            setattr(args, field, value.resolve())
    run(args)


if __name__ == "__main__":
    main()

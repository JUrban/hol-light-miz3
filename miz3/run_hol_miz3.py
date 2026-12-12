#!/usr/bin/env python3
"""Replay HOL source through Miz3 and independently recheck the written proofs."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile


def ml_string(value):
    return '"' + os.fsdecode(value).replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n') + '"'


def session(root, commands, log, marker):
    env = dict(os.environ, HOLLIGHT_DIR=str(root), HOLLIGHT_USE_MODULE="0", MIZ3_BATCH="1")
    if env.get("TMPDIR"):
        scratch = log.resolve().with_suffix(".solver-files")
        scratch.mkdir(exist_ok=True)
        commands = "temp_path := " + ml_string(scratch) + ";;\n" + commands
    args = [str(root / "ocaml-hol"), "-I", str(root)]
    if env.get("OCAML_TOPLEVEL_PATH"):
        args += ["-I", env["OCAML_TOPLEVEL_PATH"]]
    args += ["-init", str(root / "hol.ml")]
    # HOL's ordinary interactive loader may proceed past an exception. Only
    # print the completion marker inside the phrase that performed the work.
    with log.open("wb") as stream:
        subprocess.run(args, cwd=root, env=env, input=(commands + "\nexit 0;;\n").encode(),
                       stdout=stream, stderr=subprocess.STDOUT, check=True)
    with log.open(errors="replace") as stream:
        if not any(line.strip().removeprefix("# ").strip() == marker for line in stream):
            raise SystemExit(f"HOL did not complete. See {log}")


def core_loads(root):
    """Core files evaluated after the binding observer becomes available."""
    loader=(root/'hol_lib.ml').read_text()
    _,tail=loader.split('loads "fusion.ml";;',1)
    return re.findall(r'^loads "([^"/]+\.ml)";;',tail,re.M)


def source_simplifier_setup(runtime):
    # Historical batch runtimes restore only rewrites in the standalone reader.
    if b'~reader_congs' not in runtime.get('miz3_hol_history.ml', b''):
        return 'Miz3_source_scope.track_rewrites basic_rewrites set_basic_rewrites;;\n'
    return ('Miz3_source_scope.track_rewrites (fun () -> basic_rewrites (),basic_congs ())\n'
            '  (fun (rewrites,congs) ->\n'
            '    if rewrites <> basic_rewrites () then set_basic_rewrites rewrites;\n'
            '    set_basic_congs congs);;\n')


def observe_source(root, shadow, *, local_sites=(), core_files=(), runtime=None):
    for src in root.iterdir():
        if src.name != "hol_lib.ml":
            (shadow / src.name).symlink_to(src, target_is_directory=src.is_dir())
    loader = (root / "hol_lib.ml").read_text()
    install = 'loads "miz3/miz3_binding_log.ml";;\nMiz3_binding_log.install !hol_dir;;'
    if local_sites:
        entries = ';'.join(f'({ml_string(file)},{offset})' for file,offset in sorted(local_sites))
        install += f'\nMiz3_binding_log.local_sites := [{entries}];;'
    for landmark, hook in [("fusion", install),
                           ("printer", 'loads "miz3/miz3_source_scope.ml";;\nMiz3_source_scope.install ();;'),
                           ("parser", 'loads "miz3/miz3_parse_scope.ml";;\nMiz3_source_scope.track_syntax (fun () -> let syntax=Miz3_parse_scope.snapshot () in fun () -> Miz3_parse_scope.enter syntax);;'),
                           ("simp", source_simplifier_setup(runtime or runtime_snapshot(root)).strip())]:
        anchor = f'loads "{landmark}.ml";;'
        if loader.count(anchor) != 1:
            raise ValueError(f"cannot place source observer after {landmark} in hol_lib.ml")
        loader = loader.replace(anchor, anchor+'\n'+hook+'\n')
    for file in core_files:
        anchor=f'loads "{file}";;'
        if file not in core_loads(root) or loader.count(anchor)!=1:
            raise ValueError(f'No unique observed bootstrap entry for {file}')
        loader=loader.replace(anchor, f'Miz3_binding_log.observe_bootstrap {ml_string(file)} '
                                      f'(fun () -> loads {ml_string(file)});;')
    (shadow / "hol_lib.ml").write_text(loader)


def has_proofs_to_check(directory):
    results=[row.split('\t') for row in (directory/'proofs/results.tsv').read_text().splitlines()]
    manifest=[row.split('\t') for row in (directory/'proofs/checked.tsv').read_text().splitlines()]
    successful=[row for row in results if row[1]=='checked']
    if manifest!=successful or len(successful)!=len({row[0] for row in successful}):
        raise ValueError(f'Producer manifest does not match the successful proofs in {directory}')
    if successful:return True
    # Original HOL has already evaluated all declarations and observed the
    # exact sequents used for cache hits. There is no new proof text to read.
    (directory/'disk.tsv').write_text('')
    receipt={'proofs_written':0,'observed_result_rows':len(results),
             'reason':'No new proof text in the indexed producer receipts'}
    (directory/'disk-plan.json').write_text(json.dumps(receipt)+'\n')
    return False


def runtime_snapshot(root, directory=None):
    # The observer's saved OCaml modules have to agree with the code its
    # children load later, possibly hours into the development sweep.
    runtime = directory if directory is not None else root / "miz3"
    return {f.name: f.read_bytes() for f in sorted(runtime.glob("*.ml"))}


def archive_runtime(runtime, output):
    modules = output / 'modules'
    modules.mkdir(exist_ok=True)
    rows = []
    for name, data in sorted(runtime.items()):
        digest = hashlib.sha256(data).hexdigest()
        path = modules / (digest + '.ml')
        if path.exists():
            if path.read_bytes() != data:
                raise ValueError(f'Archived runtime digest differs for {name}')
        else:
            with tempfile.NamedTemporaryFile(dir=modules, delete=False) as stream:
                pending = Path(stream.name)
                stream.write(data)
            pending.replace(path)
        rows.append(f'{name}\t{digest}\n')
    return ''.join(rows)


def stage_runtime(root, shadow, files):
    library = shadow / "miz3"
    library.unlink()  # the temporary checkout initially links this directory
    library.mkdir()
    for entry in (root / "miz3").iterdir():
        if entry.name not in files and entry.suffix != ".ml":
            (library / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
    for name, data in files.items():
        (library / name).write_bytes(data)


def stage_checkout(root, shadow, files, *, observed, local_sites=(), core_files=()):
    if observed:
        observe_source(root,shadow,local_sites=local_sites,core_files=core_files,runtime=files)
    else:
        for entry in root.iterdir():
            (shadow/entry.name).symlink_to(entry,target_is_directory=entry.is_dir())
    stage_runtime(root,shadow,files)


def phrase_prefixes(root, driver, selector, spans, *, via=()):
    """Recover the source context immediately after a top-level theorem."""
    parts = selector.split(':')
    if len(parts) != 6 or parts[0] != '@binding':
        raise ValueError(f'Invalid source selector {selector}')
    _, file, line, column, name, _ = parts
    chain=[driver,*via,file] if driver!=file or via else [file]
    if len(set(chain))!=len(chain):
        raise ValueError('A source prefix cannot visit the same file twice')
    for path in chain:
        if Path(path).is_absolute() or '..' in Path(path).parts or not (root / path).is_file():
            raise ValueError(f'Unknown source path {path}')
    matches = [fields for row in spans.read_text().splitlines()
               if (fields := row.split('\t'))[:4] == [file, line, column, name]]
    if len(matches) != 1 or len(matches[0]) != 9 or matches[0][-1] != name:
        raise ValueError(f'Expected one complete, named binding for {selector}')
    data = (root / file).read_bytes()
    start, end = map(int, matches[0][4:6])
    if not 0 <= start < end <= len(data):
        raise ValueError(f'Invalid expression span for {selector}')
    lines = data.splitlines(keepends=True)
    if not 0 < int(line) <= len(lines) or not lines[int(line)-1][int(column):].startswith(name.encode()):
        raise ValueError(f'Source position does not match {selector}')
    closing = re.match(rb'\s*;;', data[end:])
    if not closing:
        raise ValueError(f'Expected a complete HOL phrase after {selector}')
    prefixes = {file: data[:end + closing.end()]}
    for parent, child in zip(chain,chain[1:]):
        source = (root / parent).read_bytes()
        pattern = rb'(?m)^(?:loadt|loads|needs)[ \t]+"' + re.escape(child.encode()) + rb'"[ \t]*;;'
        loads = list(re.finditer(pattern, source))
        if len(loads) != 1:
            raise ValueError(f'Expected one direct load of {child} in {parent}')
        prefixes[parent] = source[:loads[0].end()]
    return prefixes


def source_window(original, start, stop):
    """Keep a documented fresh-session range at its original byte positions."""
    if not 0 <= start < stop <= len(original):
        raise ValueError(f'Invalid original source range {start}..{stop}')
    if (start and original[start-1:start] != b'\n') or (stop < len(original) and original[stop-1:stop] != b'\n'):
        raise ValueError('Original source ranges must use complete source lines')
    return re.sub(rb'[^\r\n]', b' ', original[:start]) + original[start:stop]


def stage_prefixes(shadow, prefixes):
    """Copy on write only along the paths that differ from the stock checkout."""
    for name, data in prefixes.items():
        dest = shadow
        for component in Path(name).parts[:-1]:
            dest = dest / component
            if dest.is_symlink():
                original = dest.resolve()
                dest.unlink()
                dest.mkdir()
                for entry in original.iterdir():
                    (dest / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
        entry = shadow / name
        if not entry.is_symlink():
            raise ValueError(f'Expected a staged upstream source link at {name}')
        entry.unlink()
        entry.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--load", action="append", default=[], help="HOL file to load, relative to the checkout")
    parser.add_argument("--select", action="append", default=[], help="emit bindings in this source file only")
    parser.add_argument("--binding", action="append", default=[], help="emit this exact source selector")
    parser.add_argument("--retry", type=Path, help="retry failed bindings from a previous output directory")
    parser.add_argument("--through-binding", help="stop the last original load at this top-level theorem")
    parser.add_argument("--via",action="append",default=[],help="intermediate original loader on the path to --through-binding, in execution order")
    parser.add_argument("--spans", type=Path, help="byte spans from Miz3_source_spans.write on the original files")
    parser.add_argument("--reference-sequent", type=Path, help="original sequent from a full driver run")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--seconds", type=int, default=60, help="wall-clock budget per binding")
    args = parser.parse_args()
    root, out = args.root.resolve(), args.out.resolve()
    if not (root / "ocaml-hol").is_file() or not (root / "hol_loader.cmo").is_file():
        parser.error("build the stock HOL Light toplevel in --root first")
    if args.jobs < 1 or args.seconds < 1:
        parser.error("jobs and seconds must be positive")
    for f in args.load + args.select:
        if not (root / f).resolve().is_relative_to(root) or not (root / f).is_file():
            parser.error(f"unknown HOL source file {f}")
    prefixes = {}
    if args.through_binding:
        if not (args.spans and args.reference_sequent and args.load) or args.retry or args.binding or args.select:
            parser.error("--through-binding takes --load, --spans and --reference-sequent and selects one theorem")
        prefixes = phrase_prefixes(root, args.load[-1], args.through_binding, args.spans, via=args.via)
        args.binding = [args.through_binding]
        args.select = [args.through_binding.split(':')[1]]
    elif args.spans or args.reference_sequent or args.via:
        parser.error("--spans, --reference-sequent and --via require --through-binding")
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        parser.error("use an empty output directory to keep results from different revisions distinct")
    files = '[' + ';'.join(ml_string(f) for f in args.select) + ']'
    ids = set(args.binding)
    if args.retry:
        for row in (args.retry / "proofs/results.tsv").read_text().splitlines():
            name, status, _, _ = row.split('\t')
            if status not in {"checked", "declaration"}:
                ids.add(name)
        disk = args.retry / "disk.tsv"
        if disk.exists():
            for row in disk.read_text().splitlines():
                name, status = row.split('\t', 1)
                if status != "checked":
                    ids.add(name)
        if not ids:
            if disk.exists():
                print("The earlier run has no recorded failures.")
            else:
                print("The producer recorded no failures. Its independent disk report is still missing.")
            return
    local_sites = set()
    for ident in ids:
        site = re.fullmatch(r'@binding:(.+):[0-9]+:[0-9]+:(?:[^:]+\.)?__miz3_local_([0-9]+):[0-9]+',ident)
        if site:
            file = site[1]
            if not (root/file).resolve().is_relative_to(root) or not (root/file).is_file():
                parser.error(f"unknown source for local binding {ident}")
            local_sites.add((file,int(site[2])))
    runtime = runtime_snapshot(root)
    selectors = '[' + ';'.join(ml_string(s) for s in sorted(ids)) + ']'
    (out/"run.json").write_text(json.dumps(dict(roots=args.load, selected_files=args.select,
        requested_selectors=sorted(ids), captured_local_sites=sorted(local_sites),
        runtime_sha256={f:hashlib.sha256(data).hexdigest() for f,data in runtime.items()}, jobs=args.jobs, seconds=args.seconds),indent=2)+"\n")
    proofs = out / "proofs"
    if prefixes:
        receipt = {file: dict(bytes=len(data), prefix_sha256=hashlib.sha256(data).hexdigest(),
                              source_sha256=hashlib.sha256((root/file).read_bytes()).hexdigest())
                   for file, data in prefixes.items()}
        (out / 'source-prefixes.json').write_text(json.dumps(receipt, indent=2) + '\n')
    with tempfile.TemporaryDirectory(prefix="miz3-hol-") as tmp:
        shadow = Path(tmp)
        stage_checkout(root,shadow,runtime,observed=True,local_sites=local_sites)
        stage_prefixes(shadow, prefixes)
        # One enclosing phrase makes a failed source load abort generation.
        init = 'use_file_raise_failure := true;;\nlet miz3_ready = ref false;;\n'
        required = ''.join('needs ' + ml_string(f) + ';\n' for f in args.load)
        check_sites = 'Miz3_binding_log.require_local_sites ();\n' if local_sites else ''
        commands = ('#load "unix.cma";;\n'+init+'Miz3_binding_log.auto_local_proofs := true;;\n'
                    'let () = '+required+check_sites+
                    'loadt "miz3/miz3_hol_driver.ml"; miz3_ready := true;;\n')
        commands += (f'let () = if not !miz3_ready then failwith "incomplete HOL initialization"; '
                     f'run_miz3_development ~ids:{selectors} {ml_string(str(proofs))} {files} {args.jobs} {args.seconds}.;;')
        session(shadow, commands, out / 'producer.log', 'MIZ3_BATCH_COMPLETE')
    if prefixes:
        from build_miz3_sources import invented_type_key, key
        current = (proofs / (key(args.through_binding) + '.sequent')).read_bytes()
        reference = args.reference_sequent.read_bytes()
        if current != reference and (b'\n' in current or b'\n' in reference or
                                     invented_type_key(current) != invented_type_key(reference)):
            raise ValueError('The source prefix produced a different sequent from the full driver')
        (out / 'full-driver.sequent').write_bytes(reference)
    # A new normal HOL session has no captured historical values or importer.
    setup = 'let () = '+required+'needs "miz3/make.ml"; needs "miz3/miz3_hol_recheck.ml"; miz3_ready := true;;\n'
    cmd = (f'let () = if not !miz3_ready then failwith "incomplete HOL initialization"; '
           f'Miz3_hol_recheck.replay ~jobs:{args.jobs} ~seconds:{args.seconds} '
           f'{ml_string(str(proofs))} {ml_string(str(out / "disk.tsv"))}; print_endline "MIZ3_DISK_COMPLETE";;')
    if has_proofs_to_check(out):
        with tempfile.TemporaryDirectory(prefix="miz3-reader-") as tmp:
            ordinary=Path(tmp)
            stage_checkout(root,ordinary,runtime,observed=False)
            stage_prefixes(ordinary, prefixes)
            session(ordinary, init+setup+cmd, out / 'checker.log', 'MIZ3_DISK_COMPLETE')
    rows = (proofs / "results.tsv").read_text().splitlines()
    disk = (out / 'disk.tsv').read_text().splitlines()
    checked = sum(row.endswith('\tchecked') for row in disk)
    print(f"{len(rows)} source bindings, {len(disk)} emitted proofs passed production checking, "
          f"{checked} independently checked from disk")
    source_hashes = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                     for name in sorted({r.split('\t',1)[0].rsplit(':',4)[0].removeprefix('@binding:') for r in rows})}
    (out / 'sources.json').write_text(json.dumps(source_hashes, indent=2)+'\n')


if __name__ == "__main__":
    main()

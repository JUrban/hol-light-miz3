#!/usr/bin/env python3
"""Load rewritten developments in a fresh HOL and compare every embedded sequent."""
import argparse
import gzip
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

from run_hol_miz3 import session, ml_string, source_window
from miz3_native_positions import TIMED_SAMPLES, ml_limits, timing_setup

def bootstrap(tree, temporary):
    """Supply the ordinary core while constructing the checker that uses it."""
    host=Path(temporary)/'hol'; host.mkdir()
    with ZipFile(tree/'miz3-reference/bootstrap.zip') as archive:
        original=set(archive.namelist())
        for name in original:
            target=host/name
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(archive.read(name))
    for path in tree.iterdir():
        target=host/path.name
        if not target.exists():
            target.symlink_to(path,target_is_directory=path.is_dir())
        elif target.is_dir():
            for entry in path.iterdir():
                if not (target/entry.name).exists():
                    (target/entry.name).symlink_to(entry,target_is_directory=entry.is_dir())
    return host

def verification_meta(tree, reference, work, loads, expected, *, window=None):
    targets=sorted(set(expected if expected is not None else loads))
    meta=dict(files={f:sha256((tree/f).read_bytes()).hexdigest() for f in targets},
              loads=loads,source_commit=(reference/'revision.txt').read_text().strip())
    if window is not None:
        meta['source_window'] = window
    (work/'verification.json').write_text(json.dumps(meta,indent=2)+'\n')

def rewritten_source_window(file, original, rewritten, rows, start, stop):
    """Use the original session boundaries in a file with variable-length proofs."""
    original_window = source_window(original, start, stop)
    edits = sorted({(*row['original'], *row['rewritten']) for row in rows})

    def translate(offset):
        shift = 0
        for first, last, new_first, new_last in edits:
            if first < offset < last:
                raise ValueError(f'Session boundary {offset} cuts a proof in {file}')
            if last <= offset:
                shift += (new_last - new_first) - (last - first)
        return offset + shift

    first, last = translate(start), translate(stop)
    window = original_window[:start] + rewritten[first:last]
    selected = [row for row in rows if start <= row['original'][0] and row['original'][1] <= stop]
    return window, selected, dict(file=file, original_range=[start, stop],
        original_window_sha256=sha256(original_window).hexdigest(), rewritten_window_sha256=sha256(window).hexdigest())

def checked_window_selectors(spec, original, rewritten, rows, checked):
    """Match a fresh-session receipt to the exact bytes and selected positions."""
    window = spec['source_window']
    file = window['file']
    _, selected, expected = rewritten_source_window(file, original, rewritten, rows, *window['original_range'])
    selectors = {row['selector'] for row in selected}
    if (window != expected or spec['files'] != {file: window['rewritten_window_sha256']}
            or not spec['loads'] or spec['loads'][-1] != file or not selectors
            or any(checked.get(selector) != 'checked' for selector in selectors)):
        raise ValueError(f'Incomplete or different rewritten source window in {file}')
    return selectors

def stage_verification_window(tree, stock, work, file, start, stop):
    if Path(file).is_absolute() or '..' in Path(file).parts:
        raise ValueError(f'Invalid source window path {file}')
    reference = tree/'miz3-reference'
    pin = (reference/'revision.txt').read_text().strip()
    original = subprocess.check_output(['git', 'show', pin + ':' + file], cwd=stock)
    if (stock/file).read_bytes() != original:
        raise ValueError(f'Source window differs from the original checkout: {file}')
    rows = [row for line in (reference/'correspondence.jsonl').read_text().splitlines()
            if (row := json.loads(line))['file'] == file]
    window, selected, receipt = rewritten_source_window(file, original, (tree/file).read_bytes(), rows, start, stop)
    stage = work/'source-window'
    target = stage/file
    target.parent.mkdir(parents=True)
    target.write_bytes(window)
    staged_reference = stage/'miz3-reference'
    staged_reference.mkdir()
    for member in ('revision.txt', 'original-sequents.zip', 'prerequisites'):
        source = reference/member
        if source.exists():
            (staged_reference/member).symlink_to(source, target_is_directory=source.is_dir())
    (staged_reference/'correspondence.jsonl').write_text(''.join(json.dumps(row)+'\n' for row in selected))
    return stage, receipt

def track_file_returns(tree, work, targets):
    """Retain proof checks from a source whose loader returned before a later interruption."""
    entries=[]
    for name in sorted(targets):
        path=tree/name
        raw=path.read_bytes()
        entries.append('('+','.join(map(ml_string,(path,name,md5(raw).hexdigest(),sha256(raw).hexdigest())))+')')
    return (r'''let miz3_returned_oc = open_out_bin OUTPUT;;
let miz3_files_by_path = Hashtbl.create 32;;
let () = List.iter (fun (path,name,md,sha) ->
    Hashtbl.add miz3_files_by_path (Unix.realpath path) (name,md,sha)) ENTRIES;;
let miz3_file_frame : (string,unit) Hashtbl.t option ref = ref None;;
let miz3_unwrapped_loader = !Hol_loader.file_loader;;
Hol_loader.file_loader := (fun path ->
    let found=Hashtbl.find_opt miz3_files_by_path (Unix.realpath path) in
    let parent= !miz3_file_frame in
    Fun.protect ~finally:(fun () -> miz3_file_frame := parent) (fun () ->
      match found with
      | Some(name,md,sha) when Hashtbl.mem miz3_obligations name &&
                                 Digest.to_hex(Digest.file path)=md ->
          let pending=Hashtbl.copy (Hashtbl.find miz3_obligations name) in
          miz3_file_frame := Some pending;
          let ok=miz3_unwrapped_loader path in
          if ok && Hashtbl.length pending=0 && Digest.to_hex(Digest.file path)=md then
            Printf.fprintf miz3_returned_oc "%s\t%s\n%!" name sha;
          ok
      | _ -> miz3_file_frame := None; miz3_unwrapped_loader path));;
'''.replace('OUTPUT',ml_string(work/'returned-files.tsv')).replace('ENTRIES','['+';'.join(entries)+']'))

def returned_source_files(work, hashes):
    """Accept only flushed native file returns paired with this run's input hashes."""
    path=work/'returned-files.tsv'
    if not path.is_file() or not (work/'runtime.tsv').is_file():
        return set()
    returned=set()
    for line in path.read_bytes().splitlines(keepends=True):
        if not line.endswith(b'\n'):
            continue
        name,digest=line[:-1].decode().split('\t')
        if hashes.get(name)!=digest:
            raise ValueError('File-return hash differs from the input to this run: '+name)
        returned.add(name)
    return returned

def source_view(tree,stock,work):
    """Make absolute and relative source loads see the same rewritten tree."""
    if (tree/'hol.ml').is_file(): return tree
    if stock is None: raise ValueError('A sparse staging tree needs a stock checkout')
    view=work/'checkout'
    def merge(target,original,revised):
        if revised.is_dir() and original.is_dir():
            target.mkdir(exist_ok=True)
            names={p.name for p in revised.iterdir()} | {p.name for p in original.iterdir()}
            for name in sorted(names- {'.git'}):
                merge(target/name,original/name,revised/name)
        else:
            chosen=revised if revised.exists() else original
            if not target.is_symlink(): target.symlink_to(chosen,target_is_directory=chosen.is_dir())
    merge(view,stock,tree)
    return view


def verify_script(tree, reference, work, loads, expected, *, runtime=None, stock=None, step_seconds=None, view_root=None):
    rows=[json.loads(line) for line in (reference/'correspondence.jsonl').read_text().splitlines()]
    targets=set(expected if expected is not None else loads)
    required={r['selector'] for r in rows if r['file'] in targets}
    if not required: raise ValueError(f'No embedded proofs in requested files {targets}')
    # A large source tree can have several file checks running at once.
    # Stream each reference through gzip where available. Keep the uncompressed
    # format usable on HOL installations without the command-line utility.
    expected_path=work/'expected.bin'
    gunzip=shutil.which('gzip')
    if gunzip:
        expected_stream=gzip.open(expected_path,'wb',compresslevel=1)
        exe=ml_string(gunzip)
        open_expected=f'Unix.open_process_args_in {exe} [|{exe};"-dc";"--";{ml_string(expected_path)}|]'
        close_expected='match Unix.close_process_in ic with Unix.WEXITED 0 -> () | _ -> failwith "cannot decompress the sequent index"'
    else:
        expected_stream=expected_path.open('wb')
        open_expected='open_in_bin '+ml_string(expected_path)
        close_expected='close_in ic'
    with expected_stream as stream, ZipFile(reference/'original-sequents.zip') as z:
        for r in rows:
            i=r['selector']
            s=z.read(md5(i.encode()).hexdigest()+'.sequent')
            source=r['file'] if i in required else ''
            stream.write((source+'\t'+i+'\t'+str(len(s))+'\n').encode()+s)
    support=runtime or (tree if (tree/'miz3/miz3_inline.ml').is_file() else stock)
    if support is None or not (support/'miz3/miz3_inline.ml').is_file():
        raise ValueError('The selected tree or runtime must include the Miz3 inline checker')
    # Add only the runtime overlay first: its own dependency Examples/holby.ml
    # must be bootstrapped before any converted proof calls Miz3_inline.
    overlay=(view_root or work)/'runtime'
    overlay.mkdir(exist_ok=True)
    if not (overlay/'miz3').exists(): (overlay/'miz3').symlink_to(support/'miz3',target_is_directory=True)
    runtime_files=['make.ml','miz3.ml','miz3_hol_jobs.ml','miz3_hol_recheck.ml','miz3_inline.ml']
    if 'miz3/miz3_source_inventory.ml' in (support/'miz3/miz3_hol_recheck.ml').read_text():
        runtime_files.append('miz3_source_inventory.ml')
    runtime_paths=';'.join('('+ml_string(name)+','+ml_string(overlay/'miz3'/name)+')' for name in runtime_files)
    text='#load "unix.cma";;\nUnix.putenv "MIZ3_BATCH" "1";;\n'
    text+=f'let miz3_runtime () = List.map (fun (name,path) -> name,Digest.to_hex(Digest.file path)) [{runtime_paths}];;\n'
    text+='let miz3_runtime_at_load = miz3_runtime ();;\n'
    text+=f'load_path := {ml_string(overlay)} :: !load_path;;\nneeds "miz3/miz3_inline.ml";;\n'
    text+='if miz3_runtime () <> miz3_runtime_at_load then failwith "Miz3 runtime changed during load";;\n'
    text+=f'let () = let oc=open_out {ml_string(work/"runtime.tsv")} in Fun.protect ~finally:(fun () -> close_out oc) (fun () -> List.iter (fun (name,digest) -> Printf.fprintf oc "%s\\t%s\\n" name digest) miz3_runtime_at_load);;\n'

    if step_seconds is not None:
        if step_seconds<1:raise ValueError('step_seconds must be positive')
        text+=f'timeout := {int(step_seconds)};;\n'
    facts=reference/'prerequisites'
    if (facts/'by-binding.tsv').is_file():
        text+='Miz3_inline.use_prerequisites '+ml_string(facts)+';;\n'
    elif (facts/'order.txt').is_file():
        ids=(facts/'order.txt').read_text().splitlines()
        text+='List.iter (Miz3_inline.prerequisite '+ml_string(facts)+') ['+';'.join(map(ml_string,ids))+'];;\n'
    text+='let miz3_expected = Hashtbl.create 4096 and miz3_required = Hashtbl.create 1024;;\n'
    text+='let miz3_obligations : (string,(string,unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 32;;\n'
    text+=f'let miz3_oc = open_out_bin {ml_string(work/"embedded.tsv")};;\n'
    text+='''unset_jrh_lexer;;
let () = let ic=OPEN_EXPECTED in
  Fun.protect ~finally:(fun () -> CLOSE_EXPECTED) (fun () ->
    try while true do
      let row=input_line ic in match String.split_on_char '\\t' row with
       | [source;id;size] -> let s=really_input_string ic (int_of_string size) in
          Hashtbl.add miz3_expected id s;
          if source<>"" then begin
            Hashtbl.add miz3_required id ();
            if not(Hashtbl.mem miz3_obligations source) then
              Hashtbl.add miz3_obligations source (Hashtbl.create 64);
            Hashtbl.add (Hashtbl.find miz3_obligations source) id ()
          end
       | _ -> failwith "bad sequent index"
    done with End_of_file -> ());;
set_jrh_lexer;;
'''.replace('OPEN_EXPECTED',open_expected).replace('CLOSE_EXPECTED',close_expected)
    text+=track_file_returns(tree,work,targets)
    text+='''
let () = Miz3_inline.on_checked := (fun id th ->
  if Miz3_hol_recheck.sequent th <> Hashtbl.find miz3_expected id then
    failwith ("different original sequent at " ^ id);
  Hashtbl.remove miz3_required id;
  Option.iter (fun pending -> Hashtbl.remove pending id) !miz3_file_frame;
  output_string miz3_oc (id ^ "\\tchecked\\n"); flush miz3_oc);;
'''
    visible=source_view(tree,stock or runtime,view_root or work)
    text+=f'hol_dir := {ml_string(visible)};;\nSys.chdir {ml_string(visible)};;\nload_path := {ml_string(visible)} :: !load_path;;\n'
    # Existing core declarations in the stock bootstrap have different file
    # digests. Prevent a development's needs from redeclaring their constants.
    foundation=sorted({r['file'] for r in rows if '/' not in r['file']})
    for f in foundation:
        text+=f'if List.exists (fun (n,_) -> n={ml_string(f)}) !loaded_files then loaded_files := ({ml_string(f)},Digest.file {ml_string(visible/f)}) :: !loaded_files;;\n'
    text+=timing_setup(loads)
    def load_entry(file):
        # The stock bootstrap already loaded core files. A core file named
        # explicitly as a verification target must execute its rewritten
        # expressions for the required source-position receipts.
        load=('loadt ' if '/' not in file and file in targets else 'needs ')+ml_string(file)
        if file in TIMED_SAMPLES:
            load=('Fun.protect ~finally:(fun () -> miz3_recorded_timing := false) '
                  f'(fun () -> miz3_timed_source := {ml_string(file)}; miz3_recorded_limits := {ml_limits(TIMED_SAMPLES[file])}; miz3_recorded_timing := true; '+load+')')
        return load+';\n'
    text+=f'let () = if Hashtbl.length miz3_required <> {len(required)} || Hashtbl.length miz3_expected <> {len(rows)} then failwith "incomplete reference inventory";\n'+''.join(load_entry(f) for f in loads)
    text+='if Hashtbl.length miz3_required<>0 then failwith ("missing embedded source bindings: " ^ string_of_int (Hashtbl.length miz3_required)); Hol_loader.file_loader := miz3_unwrapped_loader; close_out miz3_returned_oc; close_out miz3_oc; print_endline "MIZ3_INLINE_COMPLETE";;\n'
    return text


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--host',type=Path,help='alternative built, pinned stock HOL Light checkout')
    p.add_argument('--runtime',type=Path,help='checkout providing the Miz3 importer and inline checker')
    p.add_argument('--tree',type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--load',action='append',required=True)
    p.add_argument('--step-seconds',type=int,help='Miz3 time budget for a source justification')
    p.add_argument('--expect',action='append',help='source files whose embedded bindings must all run')
    p.add_argument('--source-window',nargs=2,type=int,metavar=('START','STOP'),
                   help='check the final source in one fresh-session byte range from the original file')
    args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    if any(args.out.iterdir()):p.error('choose an empty output directory')
    tree=args.tree.resolve(); work=args.out.resolve()
    window = None
    expected = args.expect
    if args.source_window:
        if args.host is None or args.expect not in (None, args.load[-1:]):
            p.error('--source-window requires a pinned --host and checks only the last --load')
        expected = args.load[-1:]
        tree, window = stage_verification_window(tree, args.host.resolve(), work, expected[0], *args.source_window)
    code=verify_script(tree,tree/'miz3-reference',work,args.load,expected,
                       stock=args.host.resolve() if args.host else None,
                       runtime=args.runtime.resolve() if args.runtime else None,
                       step_seconds=args.step_seconds)
    verification_meta(tree,tree/'miz3-reference',work,args.load,expected,window=window)
    if window and os.environ.get('MIZ3_DMTCP_CACHE'):
        from hol_miz3_worker import WarmHOL
        server = WarmHOL(args.host.resolve(), work, False, checkpoint_preparation='')
        try:
            if not server.wait(server.start(work, code, 'verified')):
                raise SystemExit('The rewritten source window did not return after checking its proofs')
        finally:
            server.close()
    else:
        with tempfile.TemporaryDirectory(prefix='miz3-core-') as tmp:
            host=args.host.resolve() if args.host else bootstrap(tree,tmp)
            if not (host/'ocaml-hol').is_file(): p.error('build the checkout with make or provide --host')
            session(host,'use_file_raise_failure := true;;\n'+code,work/'inline.log','MIZ3_INLINE_COMPLETE')
    (work/'verified.ok').touch()
    print(f'{len((work/"embedded.tsv").read_text().splitlines())} embedded proof evaluations matched their original sequents')

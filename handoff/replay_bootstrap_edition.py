#!/usr/bin/env python3
"""Replay the released Canon and arithmetic files at their original HOL bootstrap positions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

repository = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(repository/'miz3'))
from run_hol_miz3 import ml_string
from verify_miz3_sources import verification_meta, verify_script


def replay(file, record, source, snapshot, stock, output, pin):
    work = output / file.removesuffix('.ml')
    work.mkdir(parents=True)
    tree = work/'source'
    reference = tree/'miz3-reference'
    reference.mkdir(parents=True)
    with ZipFile(source) as edition:
        root = 'hol-light/'
        ref = root + 'miz3-reference/'
        (tree/file).write_bytes(edition.read(root+file))
        if sha256((tree/file).read_bytes()).hexdigest() != record['source_sha256']:
            raise ValueError(f'The archived check used different rewritten bytes for {file}')
        rows = [line for line in edition.read(ref+'correspondence.jsonl').splitlines()
                if json.loads(line)['file'] == file]
        (reference/'correspondence.jsonl').write_bytes(b'\n'.join(rows)+b'\n')
        for member in edition.namelist():
            if member in (ref+'revision.txt',ref+'original-sequents.zip') or (
                    member.startswith(ref+'prerequisites/') and not member.endswith('/')):
                target = reference/member.removeprefix(ref)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(edition.read(member))
    if len(rows) != record['proofs'] or (reference/'revision.txt').read_text().strip() != pin:
        raise ValueError(f'The source edition lacks the matching original sequents for {file}')
    runtime = work/'checker'
    (runtime/'miz3').mkdir(parents=True)
    with ZipFile(snapshot) as archive:
        for module, digest in record['runtime_md5'].items():
            data = archive.read(f"{record['runtime']}/miz3/{module}")
            if md5(data).hexdigest() != digest:
                raise ValueError(f'The recorded checker module differs for {file}: {module}')
            (runtime/'miz3'/module).write_bytes(data)
    hol_prefix, marker, _ = (stock/'hol.ml').read_bytes().partition(b'if use_module\nthen loads "hol_lib_use_module.ml"')
    first = record['bootstrap_entry']
    library, boundary, _ = (stock/'hol_lib.ml').read_bytes().partition(f'loads "{first}";;'.encode())
    if (not marker or not boundary or sha256(hol_prefix).hexdigest() != record['hol_prefix_sha256']
            or sha256(library).hexdigest() != record['hol_lib_prefix_sha256']):
        raise ValueError(f'The original bootstrap prefix differs for {file}')
    library_file = work/'hol_lib.ml'
    library_file.write_bytes(library)
    bootstrap = work/'hol.ml'
    bootstrap.write_bytes(hol_prefix + f'loads {ml_string(library_file)};;\n'.encode())
    verification_meta(tree, reference, work, [file], [file])
    script = work/'verify.ml'
    preceding = ''.join(f'loads {ml_string(dependency)};;\n' for dependency in record['following_original_loads'])
    script.write_text(preceding + verify_script(tree,reference,work,[file],[file],stock=stock,runtime=runtime,
                                               step_seconds=record['step_seconds']))
    completed = work/'verified.ok'
    commands = (f'use_file_raise_failure := true;;\ntemp_path := {ml_string(work)};;\n'
                f'let () = try loadt {ml_string(script)}; '
                f'close_out (open_out {ml_string(completed)}); Stdlib.exit 0 '
                'with ex -> prerr_endline (Printexc.to_string ex); Stdlib.exit 1;;\n')
    env = dict(os.environ,HOLLIGHT_DIR=str(stock),HOLLIGHT_USE_MODULE='0',MIZ3_BATCH='1',TMPDIR=str(work))
    args = [stock/'ocaml-hol','-I',stock]
    if env.get('OCAML_TOPLEVEL_PATH'):
        args.extend(('-I',env['OCAML_TOPLEVEL_PATH']))
    args.extend(('-init',bootstrap))
    with (work/'replay.log').open('wb') as log:
        subprocess.run(args,cwd=stock,input=commands.encode(),stdout=log,stderr=subprocess.STDOUT,env=env,check=True)
    matched = dict(line.split('\t',1) for line in (work/'embedded.tsv').read_text().splitlines())
    expected = {json.loads(row)['selector']: 'checked' for row in rows}
    returned = (work/'returned-files.tsv').read_text()
    if (not completed.is_file() or matched != expected or returned != f"{file}\t{record['source_sha256']}\n"):
        raise ValueError(f'The original source load did not return after matching all sequents for {file}')
    print(f'{file}: {len(matched)} exact sequents matched',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock',required=True,type=Path,help='built pinned HOL Light checkout')
    parser.add_argument('--source',required=True,type=Path,help='published source release ZIP')
    parser.add_argument('--runtime',required=True,type=Path,help='bootstrap checker ZIP')
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--file',action='append',default=[])
    parser.add_argument('--jobs',type=int,default=1)
    args = parser.parse_args()
    stock, source, snapshot, output = (getattr(args,key).resolve() for key in ('stock','source','runtime','out'))
    with ZipFile(snapshot) as archive:
        manifest = json.loads(archive.read('manifest.json'))
    pin = manifest['source_commit']
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=stock,text=True).strip() != pin:
        raise ValueError('The built HOL checkout has a different original revision')
    changed = subprocess.check_output(['git','diff','--name-only','HEAD'],cwd=stock,text=True).splitlines()
    if any(not name.startswith('miz3/') for name in changed):
        raise ValueError('The HOL checkout has modified original source')
    selected = args.file or list(manifest['files'])
    output.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = [executor.submit(replay,file,manifest['files'][file],source,snapshot,stock,output,pin)
                   for file in selected]
        for future in futures:
            future.result()


if __name__ == '__main__':
    main()

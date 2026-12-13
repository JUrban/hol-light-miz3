#!/usr/bin/env python3
"""Check archived Miz3 proofs after loading their exact original HOL source prefix."""

import argparse
from hashlib import md5, sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from miz3_proof_provenance import matches_export_receipt
from run_hol_miz3 import ml_string, session

MARKER = 'MIZ3_ORIGINAL_PREFIX_PROOFS_CHECKED'


def archived_proofs(archive, stock):
    profile = json.loads(archive.read('profile.json'))
    file, = profile['roots']
    path = PurePosixPath(file)
    pin = profile['source_commit']
    if path.is_absolute() or '..' in path.parts or not re.fullmatch('[a-f0-9]{40}', pin):
        raise ValueError('Invalid original source identity in the archive')
    current = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=stock, text=True).strip()
    original = (stock / path).read_bytes()
    expected = subprocess.check_output(['git', 'show', f'{pin}:{file}'], cwd=stock)
    receipt = profile['ordinary_source_prefixes'][file]
    prefix = archive.read('source-prefix.ml')
    if (pin != current or original != expected or sha256(original).hexdigest() != receipt['original_sha256']
            or not prefix or len(prefix) >= len(original) or not original.startswith(prefix)
            or len(prefix) != receipt['bytes'] or sha256(prefix).hexdigest() != receipt['prefix_sha256']):
        raise ValueError(f'The archived original prefix differs from {file}')

    inventory = dict(line.split('\t', 1) for line in archive.read('inventory.tsv').decode().splitlines())
    manifest = archive.read('proofs/checked.tsv')
    proofs = {}
    selectors = []
    for row in manifest.decode().splitlines():
        selector, status, _, _ = row.split('\t')
        if status != 'checked' or not selector.startswith(f'@binding:{file}:') or selector in selectors:
            raise ValueError(f'Invalid checked selector {selector}')
        selectors.append(selector)
        stem = md5(selector.encode()).hexdigest()
        sequent = archive.read('proofs/' + stem + '.sequent')
        body = archive.read('proofs/' + stem + '.miz')
        exported = archive.read('proofs/' + stem + '.exported.tsv')
        if md5(sequent).hexdigest() != inventory[selector] or not matches_export_receipt(exported, selector, body, sequent):
            raise ValueError(f'The archived proof or complete original sequent differs at {selector}')
        proofs[stem + '.sequent'] = sequent
        proofs[stem + '.miz'] = body
        for extension in ('.rule', '.native'):
            if (member := 'proofs/' + stem + extension) in archive.NameToInfo:
                proofs[stem + extension] = archive.read(member)
    expected_status = ''.join(f'{selector}\tchecked\n' for selector in selectors).encode()
    disk = archive.read('disk.tsv')
    if not selectors or set(selectors) != set(profile['selected_target_positions']) or disk != expected_status:
        raise ValueError('The archive does not record independent checks for every selected proof')
    proofs['checked.tsv'] = manifest
    return prefix, proofs, expected_status


def prepare(archive, state, output, prefix, proofs, seconds, jobs):
    output.mkdir(parents=True)
    runtime = output / 'runtime'
    modules = runtime / 'miz3'
    modules.mkdir(parents=True)
    manifest = archive.read('reader-toolchain-runtime.tsv').decode().splitlines()
    names = set()
    for row in manifest:
        name, digest = row.split('\t')
        if not re.fullmatch(r'[A-Za-z0-9_]+\.ml', name) or not re.fullmatch('[a-f0-9]{64}', digest) or name in names:
            raise ValueError(f'Invalid archived reader module {name}')
        names.add(name)
        data = (state / 'modules' / (digest + '.ml')).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'The archived reader module differs for {name}')
        (modules / name).write_bytes(data)
    if 'miz3_hol_recheck.ml' not in names:
        raise ValueError('The archived runtime omits the independent reader')
    proof_dir = output / 'proofs'
    proof_dir.mkdir()
    for name, data in proofs.items():
        (proof_dir / name).write_bytes(data)
    prefix_path = output / 'original-prefix.ml'
    prefix_path.write_bytes(prefix)
    driver = output / 'native-reproduction.ml'
    driver.write_text('use_file_raise_failure := true;;\n'
                      f'loadt {ml_string(prefix_path)};;\n'
                      f'load_path := {ml_string(runtime)} :: !load_path;;\n'
                      'needs "miz3/miz3_hol_recheck.ml";;\n'
                      f'let () = Miz3_hol_recheck.replay ~jobs:{jobs} ~seconds:{seconds} '
                      f'{ml_string(proof_dir)} {ml_string(output / "disk.tsv")}; '
                      f'print_endline "{MARKER}";;\n')
    return driver


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path, help='built pinned HOL Light checkout')
    parser.add_argument('--state', required=True, type=Path, help='restored migration checkpoint')
    parser.add_argument('--archive', required=True, type=Path, help='sealed original-prefix proof archive')
    parser.add_argument('--out', required=True, type=Path, help='new replay output directory')
    parser.add_argument('--seconds', default=1800, type=int, help='time per proof')
    parser.add_argument('--jobs', default=1, type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--prepare-only', action='store_true', help='write the exact driver for an existing HOL session')
    mode.add_argument('--verify-only', action='store_true', help='validate receipts from a run of the prepared driver')
    args = parser.parse_args()
    if args.jobs < 1 or args.seconds < 1:
        parser.error('Supply positive jobs and seconds')
    stock, output = args.stock.resolve(), args.out.resolve()
    with ZipFile(args.archive) as source:
        prefix, proofs, expected = archived_proofs(source, stock)
        if not args.verify_only:
            driver = prepare(source, args.state.resolve(), output, prefix, proofs, args.seconds, args.jobs)
            if args.prepare_only:
                print(driver)
                return
            os.environ['TMPDIR'] = str(output)
            session(stock, f'loadt {ml_string(driver)};;', output / 'native.log', MARKER)
    with (output / 'native.log').open(errors='replace') as transcript:
        completed = any(line.strip().removeprefix('# ').strip() == MARKER for line in transcript)
    if not completed or (output / 'disk.tsv').read_bytes() != expected:
        raise ValueError('The independent reader did not match every complete original sequent')
    print(f'Matched {len(expected.splitlines())} complete original HOL sequents')


if __name__ == '__main__':
    main()

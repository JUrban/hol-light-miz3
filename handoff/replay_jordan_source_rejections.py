#!/usr/bin/env python3
"""Reproduce the original Jordan source check and its recorded proof rejections."""

import argparse
import csv
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

from index_remaining_files import REFERENCE, archived_jordan_rejections

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from run_hol_miz3 import ml_string, session
from verify_miz3_sources import source_view


MEMBER = REFERENCE + 'migration-evidence/jordan-original-inline-rejections.zip'
COMPLETE = 'MIZ3_INLINE_COMPLETE'


def prepare(stock, output, archive, record):
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=stock, text=True).strip()
    if pin != record['source_commit']:
        raise ValueError('The built HOL checkout has a different original revision')
    for file, digest in record['original_files'].items():
        if sha256((stock / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f'The checkout differs from the original {file}')
    output.mkdir(parents=True)
    for name in record['members']:
        if (name not in ('original-driver-prefix.ml', 'inline/expected.bin')
                and not name.startswith(('generated/', 'inline/runtime/miz3/', 'prerequisites/'))):
            continue
        path = PurePosixPath(name)
        if path.is_absolute() or '..' in path.parts:
            raise ValueError(f'Invalid archived replay member {name}')
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(archive.read(name))
    inline = output / 'inline'
    (inline / 'probe-solver-files').mkdir()
    source_view(output / 'generated', stock, inline)
    template = archive.read('inline/probe.ml').decode()
    (inline / 'probe.ml').write_text(template.replace('@OUTPUT@', ml_string(output)[1:-1]))
    commands = ('use_file_raise_failure := true;;\n'
                f'loadt {ml_string(output / "original-driver-prefix.ml")};;\n'
                f'loadt {ml_string(inline / "probe.ml")};;\n')
    (output / 'native-reproduction.ml').write_text(commands)
    return commands


def receipt_rows(data):
    lines = data.decode().splitlines()
    rows = dict(line.split('\t', 1) for line in lines)
    if len(rows) != len(lines):
        raise ValueError('The native replay visited an original source position more than once')
    return rows


def verify(output, archive, record):
    inline = output / 'inline'
    for name in ('embedded.tsv', 'probe-failures.tsv', 'runtime.tsv'):
        if receipt_rows((inline / name).read_bytes()) != receipt_rows(archive.read(name)):
            raise ValueError(f'The original Jordan replay produced a different {name}')
    if (not (inline / 'probe.ok').is_file() or
            not any(line.strip().removeprefix('# ') == COMPLETE
                    for line in (output / 'native.log').read_text(errors='replace').splitlines()) or
            sha256((output / 'generated' / record['file']).read_bytes()).hexdigest() != record['candidate_sha256']):
        raise ValueError('The recorded Jordan candidate did not return from its original loading context')
    results = json.loads(archive.read('probe-results.json'))
    print(f"Matched {len(results['matched'])} original sequents and reproduced {len(results['fallback'])} proof rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path, help='built pinned HOL Light checkout')
    parser.add_argument('--source', required=True, type=Path, help='audited source release ZIP')
    parser.add_argument('--out', required=True, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--prepare-only', action='store_true', help='write the exact source probe without running HOL')
    mode.add_argument('--verify-only', action='store_true', help='compare existing probe results to the archive')
    args = parser.parse_args()
    stock, output = args.stock.resolve(), args.out.resolve()
    with ZipFile(args.source) as source:
        pin = source.read(REFERENCE + 'revision.txt').decode().strip()
        csv_text = source.read(REFERENCE + 'original-file-coverage.csv').decode()
        coverage = {row['original_file']: row for row in csv.DictReader(csv_text.splitlines())}
        if not archived_jordan_rejections(source, pin, coverage):
            raise ValueError('The source release has no archived Jordan rejection replay')
        with ZipFile(BytesIO(source.read(MEMBER))) as archive:
            record = json.loads(archive.read('reproduction.json'))
            if not args.verify_only:
                commands = prepare(stock, output, archive, record)
                if args.prepare_only:
                    return
                session(stock, commands, output / 'native.log', COMPLETE)
            verify(output, archive, record)


if __name__ == '__main__':
    main()

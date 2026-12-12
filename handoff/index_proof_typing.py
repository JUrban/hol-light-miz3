#!/usr/bin/env python3
"""Count explicitly typed atoms in checked Miz3 proofs or compare two editions."""
import argparse
from collections import defaultdict
from contextlib import ExitStack
import csv
import json
import os
from pathlib import Path
import re
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from miz3_proof_provenance import ORIGINS, PROOF_COLUMNS, PROOF_MEMBER
from miz3_typing_stats import BLOCK_DELIMITER, REPORTS, SYNTAX
from release_miz3_sources import collect_typing_stats, proof_text, typing_candidate, typing_report


def index(read):
    groups = defaultdict(list)
    for line in read('miz3-reference/correspondence.jsonl').splitlines():
        row = json.loads(line)
        groups[row['file']].append(row)
    try:
        inventory = read('miz3-reference/sources.tsv').decode().splitlines()
    except (KeyError, FileNotFoundError):
        return groups, set(groups)
    return groups, {row['file'] for row in csv.DictReader(inventory, delimiter='\t')}


def scan_candidates(read, groups, files):
    candidates = []
    for file in sorted(groups.keys() & files):
        source = read(file)
        for row in groups[file]:
            if candidate := typing_candidate(proof_text(source, row), row):
                candidates.append(candidate)
    print(f'Scanned {sum(len(groups.get(file, ())) for file in files):,} proofs in {len(files):,} files. '
          f'Flagged {len(candidates):,} proofs in {len({row[0] for row in candidates}):,} files.', file=sys.stderr)
    return typing_report(candidates)


def proof_origins(read, proofs):
    try:
        rows = read('miz3-reference/' + PROOF_MEMBER).decode().splitlines()
    except (KeyError, FileNotFoundError) as error:
        raise ValueError('This edition has no published proof provenance report') from error
    origins = {}
    table = csv.DictReader(rows, delimiter='\t')
    if tuple(table.fieldnames or ()) != PROOF_COLUMNS:
        raise ValueError('Invalid proof provenance report columns')
    for row in table:
        key = row['file'], row['selector']
        if key in proofs:
            if (key in origins or row['origin'] not in ORIGINS or
                    row['proof_sha256'] != proofs[key][0]):
                raise ValueError(f'Proof provenance disagrees with the source proof at {key[1]}')
            origins[key] = row['origin']
    if missing := proofs.keys() - origins.keys():
        raise ValueError(f'The provenance report omits {min(missing)[1]}')
    return origins


def compare_with_provenance(current, baseline, read, read_baseline):
    current_origins = proof_origins(read, current.proofs)
    baseline_origins = proof_origins(read_baseline, baseline.proofs)
    header, *rows = current.compare(baseline).splitlines()
    output = [header + '\tbaseline_origin\tcurrent_origin']
    for row in rows:
        file, selector, _ = row.split('\t', 2)
        key = file, selector
        output.append('\t'.join((row, baseline_origins[key], current_origins[key])))
    return '\n'.join(output) + '\n'


PROOF_LAYOUT = re.compile(SYNTAX.pattern + rb'|(?P<proof_block>^[ \t]*proof[ \t\r]*$)', re.M)


def has_proof_block(body):
    """Find a saved Miz3 proof line outside strings and comments."""
    position = 0
    while match := PROOF_LAYOUT.search(body, position):
        if match.lastgroup == 'proof_block':
            return True
        position = match.end()
        if match.lastgroup != 'block_comment':
            continue
        depth = 1
        for delimiter in BLOCK_DELIMITER.finditer(body, position):
            depth += 1 if delimiter[0] == b'(*' else -1
            if depth == 0:
                position = delimiter.end()
                break
        else:
            return False
    return False


def proof_layouts(read, groups, files):
    result = {}
    for file in sorted(files):
        source = read(file)
        for row in groups[file]:
            result[file, row['selector']] = 'proof-block' if has_proof_block(proof_text(source, row)) else 'direct'
    return result


def compare_with_structure(report, current, baseline):
    header, *rows = report.splitlines()
    output = [header + '\tbaseline_layout\tcurrent_layout']
    for row in rows:
        file, selector, _ = row.split('\t', 2)
        output.append('\t'.join((row, baseline[file, selector], current[file, selector])))
    return '\n'.join(output) + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group(required=True)
    choices.add_argument('--tree', type=Path, help='rewritten HOL tree with a correspondence index')
    choices.add_argument('--source', type=Path, help='published source ZIP')
    parser.add_argument('--file', action='append', default=[], metavar='FILE',
                        help='scan only this original source path (repeatable)')
    parser.add_argument('--format', choices=('candidates', *REPORTS), default='candidates',
                        help='choose a typing table, ranked by frequency within its scope')
    parser.add_argument('--baseline', type=Path, help='compare shared proof selectors with this source ZIP')
    parser.add_argument('--with-provenance', action='store_true',
                        help='include the recorded origin before and after each shared proof in a baseline comparison')
    parser.add_argument('--with-structure', action='store_true',
                        help='include whether each saved proof uses a proof block before and after the change')
    args = parser.parse_args()
    if args.baseline and args.format != 'candidates':
        parser.error('--baseline emits a per-proof comparison and cannot be combined with --format')
    if args.with_provenance and not args.baseline:
        parser.error('--with-provenance requires --baseline')
    if args.with_structure and not args.baseline:
        parser.error('--with-structure requires --baseline')
    try:
        with ExitStack() as stack:
            if args.tree:
                def read(file):
                    return (args.tree / file).read_bytes()
            else:
                archive = stack.enter_context(ZipFile(args.source))

                def read(file):
                    return archive.read('hol-light/' + file)

            groups, inventory = index(read)
            files = set(args.file) if args.file else inventory
            if missing := files.difference(inventory):
                raise ValueError('Sources absent from the typing inventory: ' + ', '.join(sorted(missing)))
            if args.baseline:
                old_archive = stack.enter_context(ZipFile(args.baseline))

                def read_baseline(file):
                    return old_archive.read('hol-light/' + file)

                old_groups, old_inventory = index(read_baseline)
                if read_baseline('miz3-reference/revision.txt') != read('miz3-reference/revision.txt'):
                    raise ValueError('Source editions have different original revisions')
                shared_files = files & groups.keys() & old_inventory & old_groups.keys()
                current = collect_typing_stats(read, groups, shared_files)
                baseline = collect_typing_stats(read_baseline, old_groups, shared_files)
                if args.with_provenance:
                    report = compare_with_provenance(current, baseline, read, read_baseline)
                else:
                    report = current.compare(baseline)
                if args.with_structure:
                    layouts = proof_layouts(read, groups, shared_files)
                    old_layouts = proof_layouts(read_baseline, old_groups, shared_files)
                    report = compare_with_structure(report, layouts, old_layouts)
            elif args.format == 'candidates':
                report = scan_candidates(read, groups, files)
            else:
                report = collect_typing_stats(read, groups, files).report(args.format)
    except ValueError as error:
        parser.error(str(error))
    try:
        sys.stdout.write(report)
        sys.stdout.flush()
    except BrokenPipeError:
        # A downstream command such as head may finish before the report.
        # Redirect the buffered stream so interpreter shutdown can flush it.
        with open(os.devnull, 'wb') as sink:
            os.dup2(sink.fileno(), sys.stdout.fileno())

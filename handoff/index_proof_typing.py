#!/usr/bin/env python3
"""Count explicitly typed atoms in checked Miz3 proofs or compare two editions."""
import argparse
from collections import defaultdict
from contextlib import ExitStack
import csv
import json
import os
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from miz3_typing_stats import REPORTS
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
    args = parser.parse_args()
    if args.baseline and args.format != 'candidates':
        parser.error('--baseline emits a per-proof comparison and cannot be combined with --format')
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
                report = current.compare(baseline)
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

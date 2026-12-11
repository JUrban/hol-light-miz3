#!/usr/bin/env python3
"""Find checked Miz3 proofs whose explicit type ascriptions warrant review."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from release_miz3_sources import proof_text, typing_candidate, typing_report


def scan(read):
    groups = defaultdict(list)
    for line in read('miz3-reference/correspondence.jsonl').splitlines():
        row = json.loads(line)
        groups[row['file']].append(row)
    candidates = []
    for file, rows in groups.items():
        source = read(file)
        for row in rows:
            if candidate := typing_candidate(proof_text(source, row), row):
                candidates.append(candidate)
    print(f'Scanned {sum(map(len, groups.values())):,} proofs in {len(groups):,} files. '
          f'Flagged {len(candidates):,} proofs in {len({row[0] for row in candidates}):,} files.', file=sys.stderr)
    return typing_report(candidates)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group(required=True)
    choices.add_argument('--tree', type=Path, help='rewritten HOL tree with a correspondence index')
    choices.add_argument('--source', type=Path, help='published source ZIP')
    args = parser.parse_args()
    if args.tree:
        report = scan(lambda file: (args.tree / file).read_bytes())
    else:
        with ZipFile(args.source) as archive:
            report = scan(lambda file: archive.read('hol-light/' + file))
    sys.stdout.write(report)

#!/usr/bin/env python3
"""Recover portable original-context receipts from a published source ZIP."""
import argparse
from collections import defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile


REFERENCE = 'hol-light/miz3-reference/'


def table(archive, member):
    return csv.DictReader(archive.read(REFERENCE + member).decode().splitlines(), delimiter='\t')


def restore(archive, output):
    pin = archive.read(REFERENCE + 'revision.txt').decode().strip()
    receipts = defaultdict(dict)
    expected = defaultdict(set)
    positions = defaultdict(list)
    for line in archive.read(REFERENCE + 'correspondence.jsonl').splitlines():
        row = json.loads(line)
        expected[row['file']].add(row['selector'])
        positions[row['file']].append(row)
    for row in table(archive, 'sources.tsv'):
        file = row['file']
        runs = row['complete_inline_runs']
        if not runs:
            continue
        digest = row['released_sha256']
        if sha256(archive.read('hol-light/' + file)).hexdigest() != digest:
            raise ValueError(f'Published file digest differs for {file}')
        for run in runs.split(','):
            if Path(run).name != run or run in ('', '.', '..'):
                raise ValueError(f'Invalid receipt name {run!r}')
            receipts[run][file] = digest

    windows = {}
    member = REFERENCE + 'source-window-checks.jsonl'
    if member in archive.NameToInfo:
        for line in archive.read(member).splitlines():
            spec = json.loads(line)
            run = spec.pop('run')
            file = spec['file']
            if Path(run).name != run or run in ('', '.', '..') or run in receipts:
                raise ValueError(f'Invalid source window receipt name {run!r}')
            receipts[run][file] = spec['rewritten_window_sha256']
            windows[run] = spec

    returns = defaultdict(dict)
    if REFERENCE + 'returned-files.tsv' in archive.NameToInfo:
        for row in table(archive, 'returned-files.tsv'):
            run, file = row['run'], row['file']
            if receipts[run].get(file) != row['released_sha256']:
                raise ValueError(f'Published return digest differs for {run}: {file}')
            if file in returns[run]:
                raise ValueError(f'Duplicate published return for {run}: {file}')
            returns[run][file] = row

    for run, files in sorted(receipts.items()):
        prefix = REFERENCE + 'checks/' + run
        spec = json.loads(archive.read(prefix + '.json'))
        if spec['source_commit'] != pin or any(spec['files'].get(f) != v for f, v in files.items()):
            raise ValueError(f'Published verification spec differs for {run}')
        spec['files'] = files
        data = archive.read(prefix + '.tsv')
        checked = dict(line.split('\t', 1) for line in data.decode().splitlines())
        if window := windows.get(run):
            file = window['file']
            start, stop = window['original_range']
            required = {row['selector'] for row in positions[file]
                        if start <= row['original'][0] and row['original'][1] <= stop}
            runtime = prefix + '-runtime.tsv'
            if spec.get('source_window') != window or runtime not in archive.NameToInfo or not required:
                raise ValueError(f'Published source window differs for {run}')
        else:
            required = {selector for file in files for selector in expected[file]}
        if any(checked.get(selector) != 'checked' for selector in required):
            raise ValueError(f'Published proof receipts are incomplete for {run}')

        returned = returns[run]
        statuses = {row['run_status'] for row in returned.values()}
        if len(statuses) > 1 or statuses - {'completed', 'file returned before driver completion'}:
            raise ValueError(f'Invalid published return status for {run}')
        if any(row['load_files'] != '|'.join(spec['loads']) for row in returned.values()):
            raise ValueError(f'Published load order differs for {run}')

        folder = output / run
        folder.mkdir()
        (folder / 'verification.json').write_text(json.dumps(spec, indent=2) + '\n')
        (folder / 'embedded.tsv').write_bytes(data)
        returned_files = files if window else returned
        (folder / 'returned-files.tsv').write_text(''.join(f'{file}\t{files[file]}\n' for file in sorted(returned_files)))
        if not statuses or statuses == {'completed'} or files.keys() - returned.keys():
            if statuses == {'file returned before driver completion'}:
                if 'interrupted_driver' not in spec:
                    raise ValueError(f'Missing interrupted driver evidence for {run}')
            (folder / 'verified.ok').touch()
        runtime = prefix + '-runtime.tsv'
        if runtime in archive.NameToInfo:
            (folder / 'runtime.tsv').write_bytes(archive.read(runtime))
    return len(receipts), len({file for files in receipts.values() for file in files})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if any(args.out.iterdir()):
        parser.error('Choose an empty receipt directory')
    with ZipFile(args.source) as source:
        runs, files = restore(source, args.out)
    print(f'Recovered {runs} original-context runs covering {files} rewritten files')

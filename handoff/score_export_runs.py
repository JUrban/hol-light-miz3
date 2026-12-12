#!/usr/bin/env python3
"""Compare native export runs over the same original proof selector set."""

import argparse
from collections import Counter
from hashlib import file_digest, md5, sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from miz3_proof_provenance import MANUAL, matches_export_receipt
from miz3_typing_stats import typed_symbols


def archive_rows(archive, member):
    if member not in archive.NameToInfo:
        return {}
    rows = {}
    for line in archive.read(member).decode().splitlines():
        selector, *columns = line.split('\t')
        if selector in rows:
            raise ValueError(f'Duplicate {member} entry for {selector}')
        rows[selector] = columns
    return rows


def whole_file_checks(candidate):
    if candidate is None:
        return {}
    tree = candidate / 'generated'
    check = candidate / 'inline'
    spec = json.loads((check / 'verification.json').read_text())
    returned = dict(line.split('\t') for line in (check / 'returned-files.tsv').read_text().splitlines())
    for file, digest in returned.items():
        if digest != spec['files'][file] or sha256((tree / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Whole-file receipt identifies different source bytes for {file}')
    matched = set((check / 'embedded.tsv').read_text().splitlines())
    correspondence = tree / 'miz3-reference' / 'correspondence.jsonl'
    return {row['selector']: row['proof_sha256']
            for line in correspondence.read_text().splitlines() if (row := json.loads(line))['file'] in returned
            and f"{row['selector']}\tchecked" in matched}


def score(label, archive_path, candidate):
    whole_checks = whole_file_checks(candidate)
    with archive_path.open('rb') as stream:
        digest = file_digest(stream, 'sha256').hexdigest()
    with ZipFile(archive_path) as archive:
        profile = json.loads(archive.read('profile.json'))
        targets = sorted(profile.get('selected_target_positions', ()))
        if not targets or len(targets) != len(set(targets)):
            raise ValueError(f'{label} needs an explicit set of distinct proof targets')
        inventory = archive_rows(archive, 'inventory.tsv')
        produced = archive_rows(archive, 'proofs/results.tsv')
        disk = archive_rows(archive, 'disk.tsv')
        rows = []
        for selector in targets:
            original, = inventory.get(selector, (None,))
            result, flags, detail = produced.get(selector, (None, '', ''))
            reader, = disk.get(selector, (None,))
            origin = None
            counts = None
            in_source = False
            if reader == 'checked':
                stem = 'proofs/' + md5(selector.encode()).hexdigest()
                proof = archive.read(stem + '.miz')
                sequent = archive.read(stem + '.sequent')
                if result != 'checked' or md5(sequent).hexdigest() != original:
                    raise ValueError(f'Independent check disagrees with the original inventory for {selector}')
                flags = set(flags.split(','))
                if flags & MANUAL:
                    origin = 'hand_edited'
                elif 'upstream-miz3' in flags:
                    origin = 'upstream_miz3'
                elif stem + '.exported.tsv' in archive.NameToInfo:
                    receipt = archive.read(stem + '.exported.tsv')
                    exact = matches_export_receipt(receipt, selector, proof, sequent)
                    origin = 'automatic' if exact else 'changed_after_export'
                else:
                    origin = 'unknown'
                counts = dict(sorted(typed_symbols(proof).items()))
                in_source = whole_checks.get(selector) == sha256(proof).hexdigest()
            rows.append(dict(selector=selector, original_sequent_md5=original, exporter=result,
                             exporter_detail=detail, independent_reader=reader, origin=origin,
                             whole_rewritten_file_checked=in_source, explicit_types_by_symbol=counts))
        load_trace = (archive.read('load-trace.tsv').decode().splitlines()
                      if 'load-trace.tsv' in archive.NameToInfo else [])
        shared = profile.get('shared_needs_in_order', [])
        if not shared and profile.get('shared_first_need'):
            shared = [profile['shared_first_need']]
        driver = {key: profile[key] for key in ('original_driver', 'original_driver_sha256',
                                                'original_driver_prefix_sha256', 'original_driver_prefix_bytes')
                  if key in profile}
        if driver and 'source-prefix.ml' in archive.NameToInfo:
            data = archive.read('source-prefix.ml')
            if (len(data) != driver.get('original_driver_prefix_bytes') or
                    sha256(data).hexdigest() != driver.get('original_driver_prefix_sha256')):
                raise ValueError(f'{label} has different bytes for the recorded original driver prefix')
        return dict(label=label, archive_sha256=digest, roots=profile['roots'], load_trace=load_trace,
                    shared_needs=shared, source_prefixes=profile.get('ordinary_source_prefixes', {}), driver_context=driver,
                    status=archive.read('status.txt').decode().strip(), attempted=len(rows),
                    observed=sum(r['original_sequent_md5'] is not None for r in rows),
                    independent_checks=sum(r['independent_reader'] == 'checked' for r in rows),
                    whole_rewritten_file_checks=sum(r['whole_rewritten_file_checked'] for r in rows),
                    proof_origins=dict(Counter(r['origin'] for r in rows if r['origin'])),
                    repaired_source_context=bool(profile.get('source_compatibility')), proofs=rows)


def compare(runs):
    first = runs[0]
    selectors = [r['selector'] for r in first['proofs']]
    sequents = {}
    for run in runs:
        if (any(run[key] != first[key] for key in ('roots', 'shared_needs', 'source_prefixes', 'driver_context')) or
                [r['selector'] for r in run['proofs']] != selectors):
            raise ValueError('The runs selected different original sources or proof positions')
        if run['load_trace'] and first['load_trace'] and run['load_trace'] != first['load_trace']:
            raise ValueError('The original load traces differ')
        for row in run['proofs']:
            selector, original = row['selector'], row['original_sequent_md5']
            if original and sequents.setdefault(selector, original) != original:
                raise ValueError(f'The original sequent differs for {selector}')
    return runs


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', nargs=3, action='append', required=True, metavar=('LABEL', 'ARCHIVE', 'CANDIDATE'),
                        help='native profile archive and candidate directory, or - for no whole-file evidence')
    args = parser.parse_args()
    scored = [score(label, Path(archive), Path(candidate) if candidate != '-' else None)
              for label, archive, candidate in args.run]
    print(json.dumps(compare(scored), indent=2, sort_keys=True))

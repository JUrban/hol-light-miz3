#!/usr/bin/env python3
"""Audit a paired source release and native proof corpus against the pinned Git tree."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import gzip
from hashlib import md5, sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from zipfile import ZipFile

from index_remaining_files import evidence_rows

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from build_miz3_sources import same_sequent_up_to_invented_types
from miz3_proof_sites import compare_sites
from miz3_proof_provenance import (FILE_MEMBER as PROVENANCE_FILES, HISTORY_MEMBER as PROVENANCE_HISTORY,
                                   PROOF_MEMBER as PROVENANCE_PROOFS, ProofProvenance, uses_archive_matches)
from miz3_typing_stats import HISTORY_MEMBER, REPORTS, TypingStats
from release_miz3_sources import (RUNTIME, audit_preservation, original_file_coverage, proof_text,
                                  typing_candidate, typing_report)
from verify_miz3_sources import checked_window_selectors


REFERENCE = 'hol-light/miz3-reference/'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table(archive, member, delimiter='\t'):
    return list(csv.DictReader(archive.read(member).decode().splitlines(), delimiter=delimiter))


def by_key(rows, key):
    indexed = {row[key]: row for row in rows}
    require(len(indexed) == len(rows), f'Duplicate {key} in archived ledger')
    return indexed


def comparable_file_evidence(row, state):
    # Exact associations carry archived proof or attempt records. Enclosing
    # locations and positions lacking a record are supplemental parser data.
    calls = []
    for call in row['retained_literal_calls']:
        item = {key: value for key, value in call.items()
                if key not in ('enclosing_binding_positions', 'original_binding_positions')}
        positions = [pos for pos in call.get('original_binding_positions', ())
                     if pos['independently_checked'] or pos['outstanding_attempt_selectors']]
        if positions:
            item['original_binding_positions'] = sorted(
                positions, key=lambda pos: (pos['line'], pos['byte_column'], pos['name']))
        calls.append(item)
    result = dict(row, retained_literal_calls=calls)
    if state is None:
        # A checkpoint is optional. Only compare the claims reconstructed
        # from the pinned tree and the two public archives in this mode.
        result['proof_generators'] = [{key: value for key, value in record.items() if key != 'checkpoint_evidence'}
                                      for record in row['proof_generators']]
        checkpoint_keys = {'runtime_snapshots', 'binding_replay', 'jordan_replay', 'corpus_replay'}
        result['outstanding_attempts'] = [{key: value for key, value in record.items() if key not in checkpoint_keys}
                                           for record in row['outstanding_attempts']]
    return result


def audit_file_evidence(stock, source, corpus, ledger, state=None, *, require_contexts=False):
    with gzip.open(ledger, 'rt') as stream:
        supplied = by_key([json.loads(line) for line in stream], 'file')
    expected = by_key(list(evidence_rows(source, corpus, state=state, stock=stock, prior_evidence=ledger)), 'file')
    require(supplied.keys() == expected.keys(), 'File evidence and release enumerate different original sources')
    counts = dict(original_files=len(expected), retained_calls=0, generator_calls=0, exact_binding_calls=0,
                  original_load_failure_calls=0, observer_failure_calls=0)
    without_proofs = 0
    partial_files = []
    for file, row in expected.items():
        actual = comparable_file_evidence(supplied[file], state)
        reconstructed = comparable_file_evidence(row, state)
        if actual != reconstructed:
            changed = sorted(key for key in actual.keys() | reconstructed.keys()
                             if actual.get(key) != reconstructed.get(key))
            raise ValueError(f'File evidence differs for {file} in {", ".join(changed)}')
        if require_contexts:
            if not int(row['coverage']['independently_checked_positions']):
                without_proofs += 1
                roles = ('bootstrap_source_role', 'parser_source_role', 'dependency_loader', 'proof_generators')
                attempts = ('original_source_failures', 'original_computed_examples', 'original_interactive_source_checks',
                            'original_native_source_checks', 'original_source_load_limits', 'source_window_receipts',
                            'outstanding_attempts', 'source_exceptions')
                inventory = row['inventory']
                recorded = ('successful_load_inventory', 'observed_declarations', 'observed_unresolved_bindings')
                require(any(row.get(key) for key in (*roles, *attempts)) or any(inventory.get(key) for key in recorded),
                        f'Missing original source role, inventory, or replay evidence for {file}')
            elif not row['complete_file_receipts']:
                require(row['source_window_receipts'] or row.get('original_interactive_source_checks'),
                        f'Missing original source check for rewritten file {file}')
                partial_files.append(file)
        generators = {tuple(record['original_range']) for record in row['proof_generators']
                      if 'corpus_transcript' in record or 'ordinary_transcript' in record}
        for call in reconstructed['retained_literal_calls']:
            position = tuple(call['original_range'])
            counts['retained_calls'] += 1
            if position in generators:
                counts['generator_calls'] += 1
            elif call.get('original_binding_positions'):
                counts['exact_binding_calls'] += 1
            elif call.get('unobserved_local_attempts'):
                counts['observer_failure_calls'] += 1
            elif call.get('earlier_original_load_failures'):
                counts['original_load_failure_calls'] += 1
            else:
                raise ValueError(f'Missing exact retained call evidence at {file}:{position[0]}')
    if require_contexts:
        counts.update(files_without_saved_proofs=without_proofs, partial_rewritten_files=sorted(partial_files))
    return counts


def audit_prior_originals(corpus, mappings, sequents, pairs):
    prior = {selector: row['prior_original_sequent_digests'] for selector, row in mappings.items()
             if 'prior_original_sequent_digests' in row}
    if not prior:
        return
    indexed = defaultdict(dict)
    for row in table(corpus, 'proof-index.tsv'):
        selector, digest = row['selector'], row['sequent_sha256']
        if digest in prior.get(selector, ()):
            indexed[selector].setdefault(digest, row['proof'])
    for selector, digests in prior.items():
        key = md5(selector.encode()).hexdigest()
        current = sequents.read(key + '.sequent')
        require(digests and digests == sorted(set(digests)) and sha256(current).hexdigest() not in digests and
                not mappings[selector].get('kernel_rule'), f'Invalid prior original digests at {selector}')
        require(indexed[selector].keys() == set(digests), f'Missing prior archived original at {selector}')
        for digest, member in indexed[selector].items():
            suffix = '/proofs/' + key + '.miz'
            require(member.endswith(suffix), f'Invalid prior archived proof at {selector}')
            prefix = member.removesuffix(suffix) + '/'
            stem = member.removesuffix('.miz')
            previous = corpus.read(stem + '.sequent')
            require(pairs(corpus, prefix + 'disk.tsv').get(selector) == 'checked' and
                    stem + '.rule' not in corpus.NameToInfo and sha256(previous).hexdigest() == digest and
                    same_sequent_up_to_invented_types(previous, current),
                    f'Different prior original sequent at {selector}')


def audit(stock, source, corpus, *, require_original_inventories=False):
    pin = source.read(REFERENCE + 'revision.txt').decode().strip()
    require(json.loads(corpus.read('summary.json'))['commit'] == pin, 'Corpus and source revisions differ')
    for archive in (source, corpus):
        require(len(set(archive.namelist())) == len(archive.namelist()), 'Duplicate archive member')
        require(archive.testzip() is None, f'Invalid archive CRC in {archive.filename}')
    rows = [json.loads(line) for line in source.read(REFERENCE + 'correspondence.jsonl').splitlines()]
    mappings = by_key(rows, 'selector')
    proofs = by_key(table(corpus, 'source-proofs.tsv'), 'selector')
    require(mappings.keys() == proofs.keys(), 'Missing or extra position in the paired proof index')
    prerequisites = REFERENCE + 'prerequisites/'
    binding_member = prerequisites + 'by-binding.tsv'
    if binding_member in source.NameToInfo:
        order = set(source.read(prerequisites + 'order.txt').decode().splitlines())
        owners = set()
        for line in source.read(binding_member).decode().splitlines():
            if not line:
                continue
            selector, *dependencies = line.split('\t')
            require(selector in mappings and selector not in owners and dependencies
                    and all(dependencies) and set(dependencies) <= order,
                    f'Invalid prerequisite binding {selector}')
            owners.add(selector)
            for dependency in dependencies:
                stem = prerequisites + md5(dependency.encode()).hexdigest()
                require(stem + '.miz' in source.NameToInfo and stem + '.sequent' in source.NameToInfo,
                        f'Missing prerequisite proof {dependency}')
    files = by_key(table(source, REFERENCE + 'sources.tsv'), 'file')
    coverage = by_key(table(source, REFERENCE + 'original-file-coverage.csv', ','), 'original_file')
    require(files.keys() == coverage.keys(), 'File ledgers do not cover the same original sources')
    placements = defaultdict(list)
    for row in rows:
        placements[row['file']].append(row)
    window_checks = defaultdict(list)
    window_member = REFERENCE + 'source-window-checks.jsonl'
    if window_member in source.NameToInfo:
        windows = [json.loads(line) for line in source.read(window_member).splitlines()]
        for run, window in by_key(windows, 'run').items():
            require(Path(run).name == run and run not in ('', '.', '..'), f'Invalid window receipt {run}')
            window_checks[window['file']].append(window)
        require(window_checks.keys() <= placements.keys(), 'Source window receipt has no rewritten proof positions')
    typing_member = REFERENCE + 'proof-typing-candidates.tsv'
    typing_available = typing_member in source.NameToInfo
    typing_candidates = []
    typing_members = {REFERENCE + name for name in (*REPORTS.values(), HISTORY_MEMBER)}
    typing_stats = TypingStats() if typing_members & source.NameToInfo.keys() else None
    require(typing_stats is None or typing_members <= source.NameToInfo.keys(), 'Incomplete proof typing tables')
    proof_sites = defaultdict(list)
    site_scans = {}
    sites_member = REFERENCE + 'proof-sites.tsv'
    if sites_member in source.NameToInfo:
        for row in table(source, sites_member):
            proof_sites[row['file']].append(row)
        site_scans = by_key(table(source, REFERENCE + 'proof-site-files.tsv'), 'file')
        require(site_scans.keys() == files.keys(), 'Proof call scan and source ledger enumerate different files')
    require(proof_sites.keys() <= files.keys(), 'Proof sites contain a file outside the source ledger')

    @cache
    def pairs(archive, member):
        return dict(line.split('\t', 1) for line in archive.read(member).decode().splitlines())

    seen = set()
    receipts = 0
    window_positions = 0
    original_inventories = 0
    absent_from_proof_inventory = {}
    original_call_digests = 0
    args = ['git', '-C', str(stock), 'archive', '--format=tar', pin]
    with ZipFile(BytesIO(source.read(REFERENCE + 'original-sequents.zip'))) as sequents, subprocess.Popen(args, stdout=subprocess.PIPE) as git:
        with tarfile.open(fileobj=git.stdout, mode='r|') as snapshot:
            for entry in snapshot:
                file = entry.name
                if not entry.isfile() or not file.endswith(('.ml', '.hl')):
                    continue
                seen.add(file)
                if typing_stats is not None:
                    typing_stats.by_file[file]
                original = snapshot.extractfile(entry).read()
                released = source.read('hol-light/' + file)
                file_row = files[file]
                coverage_row = coverage[file]
                require(sha256(original).hexdigest() == file_row['original_sha256'] == coverage_row['original_sha256'], file)
                require(sha256(released).hexdigest() == file_row['released_sha256'], file)
                changes = placements.get(file, [])
                runs = file_row['complete_inline_runs'].split(',') if file_row['complete_inline_runs'] else []
                scan_status = 'unscanned'
                calls = []
                sites = proof_sites.get(file, ())
                if site_scans:
                    scan = site_scans[file]
                    locations = [(int(site['original_start']), int(site['original_end']), site['enclosing_bindings'])
                                 for site in sites]
                    scan_data = (scan['original_sha256'], scan['diagnostic'], scan['parser'])
                    summary, calls = compare_sites(file, original, released, scan_data, locations, changes)
                    require(summary == tuple(scan.values()), f'Proof call scan differs for {file}')
                    for site, call in zip(sites, calls, strict=True):
                        require(tuple(site.values()) == call[:len(site)],
                                f'Proof call placement or digest differs at {file}:{call[1]}')
                    scan_status = summary[2]
                original_call_digests += sum('original_call_sha256' in site for site in sites)
                expected_coverage = original_file_coverage(file, original, changes, runs, scan_status, calls)
                require(tuple(coverage_row.values()) == tuple(map(str, expected_coverage)),
                        f'Coverage totals differ for {file}')
                require(len(changes) == int(file_row['embedded']) == int(coverage_row['independently_checked_positions']), file)
                if changes:
                    audit_preservation(original, released, changes)
                elif not (file.startswith('miz3/') and file.removeprefix('miz3/') in RUNTIME):
                    require(original == released, f'Changed source without a proof position: {file}')
                require(bool(runs) == bool(int(coverage_row['whole_rewritten_file_checked'])), file)
                for run in runs:
                    spec = json.loads(source.read(REFERENCE + 'checks/' + run + '.json'))
                    require(spec['source_commit'] == pin and spec['files'][file] == file_row['released_sha256'], file)
                    report = pairs(source, REFERENCE + 'checks/' + run + '.tsv')
                    require(all(report.get(row['selector']) == 'checked' for row in changes), file)
                chosen = set()
                for window in window_checks.get(file, ()):
                    run = window['run']
                    check = REFERENCE + 'checks/' + run
                    spec = json.loads(source.read(check + '.json'))
                    expected = {key: value for key, value in window.items() if key != 'run'}
                    require(run not in runs and spec['source_commit'] == pin
                            and spec.get('source_window') == expected and check + '-runtime.tsv' in source.NameToInfo,
                            f'Source window receipt differs for {file}')
                    chosen.update(checked_window_selectors(spec, original, released, changes,
                                                           pairs(source, check + '.tsv')))
                if chosen and not runs:
                    require(chosen == {row['selector'] for row in changes},
                            f'Rewritten source windows omit checked proofs in {file}')
                window_positions += len(chosen)
                receipts += bool(runs)
                for row in changes:
                    selector = row['selector']
                    proof = proofs[selector]
                    member = proof['proof']
                    key = md5(selector.encode()).hexdigest()
                    require(member.endswith('/proofs/' + key + '.miz'), selector)
                    prefix = member.split('/proofs/', 1)[0] + '/'
                    require(pairs(corpus, prefix + 'disk.tsv').get(selector) == 'checked', selector)
                    body = corpus.read(member)
                    require(sha256(body).hexdigest() == proof['proof_sha256'] and body == proof_text(released, row), selector)
                    if typing_available and (candidate := typing_candidate(body, row)):
                        typing_candidates.append(candidate)
                    if typing_stats is not None:
                        typing_stats.add(row, body)
                    sequent = sequents.read(key + '.sequent')
                    require(sequent == corpus.read(member.removesuffix('.miz') + '.sequent'), selector)
                    require(sha256(sequent).hexdigest() == proof['sequent_sha256'], selector)
                    inventory = prefix + 'inventory.tsv'
                    digest = md5(sequent).hexdigest()
                    if inventory in corpus.NameToInfo and selector in pairs(corpus, inventory):
                        require(digest == pairs(corpus, inventory)[selector], selector)
                        original_inventories += 1
                    else:
                        absent_from_proof_inventory[selector] = digest
        git.stdout.close()
        require(git.wait() == 0, 'Unable to read the pinned Git tree')
        audit_prior_originals(corpus, mappings, sequents, pairs)
    # A later re-export can reuse a sequent independently recorded in an
    # earlier original-source run. Match the selector and serialized digest.
    unmatched = absent_from_proof_inventory.copy()
    for member in corpus.namelist():
        if not unmatched:
            break
        if member.startswith('runs/') and member.endswith('/inventory.tsv'):
            for line in corpus.read(member).decode().splitlines():
                selector, _, digest = line.partition('\t')
                if unmatched.get(selector) == digest:
                    del unmatched[selector]
    if require_original_inventories:
        require(not unmatched, 'Missing archived original inventory for '
                f'{len(unmatched)} proof positions ({", ".join(sorted(unmatched)[:5])})')
    require(seen == files.keys() and set(placements) <= seen, 'Original tracked sources and published ledger differ')
    if typing_available:
        require(source.read(typing_member) == typing_report(typing_candidates).encode(),
                'The type annotation review table differs from the checked proof bodies')
    if typing_stats is not None:
        for kind, name in REPORTS.items():
            require(source.read(REFERENCE + name) == typing_stats.report(kind).encode(),
                    f'The typing counts in {name} differ from the checked proof bodies')
        history = source.read(REFERENCE + HISTORY_MEMBER).decode()
        require(history == typing_stats.history(history), 'Incomplete or inconsistent typing history')
        snapshot = typing_stats.snapshot() + '\t'
        current_files = {line.split('\t', 2)[1] for line in history.splitlines() if line.startswith(snapshot)}
        require(current_files == seen, 'Typing history and current edition list different source files')
    result = dict(source_commit=pin, original_files=len(seen), source_positions=len(rows), files_with_proofs=len(placements),
                  complete_file_receipts=receipts, positions_with_original_inventory=original_inventories,
                  positions_with_archived_original_inventory=len(rows)-len(unmatched),
                  original_call_digests=original_call_digests, positions_with_source_window_checks=window_positions)
    provenance_members = {REFERENCE + name for name in (PROVENANCE_PROOFS, PROVENANCE_FILES, PROVENANCE_HISTORY)}
    if provenance_members & source.NameToInfo.keys():
        require(provenance_members <= source.NameToInfo.keys(), 'Incomplete proof provenance reports')
        provenance = ProofProvenance(corpus, seen, archive_matches=uses_archive_matches(source, REFERENCE))
        for member in (PROVENANCE_PROOFS, PROVENANCE_FILES):
            require(source.read(REFERENCE + member) == provenance.report(member).encode(),
                    f'The proof provenance evidence differs from {member}')
        history = source.read(REFERENCE + PROVENANCE_HISTORY).decode()
        require(history == provenance.history(history), 'Incomplete or inconsistent proof provenance history')
        result['proof_provenance'] = provenance.summary()
    runtime = REFERENCE + 'importer-runtime.json'
    if runtime in source.NameToInfo:
        receipt = json.loads(source.read(runtime))
        transcript = gzip.decompress(source.read(REFERENCE + 'importer-regression.log.gz'))
        require(receipt['source_commit'] == pin and receipt['native_import_regression'] == 'passed' and
                re.fullmatch('[a-f0-9]{40}', receipt['importer_commit']) and
                sha256(transcript).hexdigest() == receipt['transcript_sha256'] and
                b'Miz3 HOL import regression passed' in transcript.splitlines(),
                'The importer receipt differs from the native regression')
        require(set(receipt['files']) == set(RUNTIME), 'The importer receipt omits runtime files')
        for module, digest in receipt['files'].items():
            require(sha256(source.read('hol-light/miz3/' + module)).hexdigest() == digest,
                    f'The released importer differs from the regression for {module}')
        result['importer_runtime_commit'] = receipt['importer_commit']
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--ledger', type=Path, help='verify the companion gzip file evidence ledger')
    parser.add_argument('--state', type=Path, help='also validate ledger runtime references against the restored checkpoint')
    parser.add_argument('--require-original-inventories', action='store_true',
                        help='require exact archived original proof inventories and original context evidence for ledger files')
    args = parser.parse_args()
    if args.state is not None and args.ledger is None:
        parser.error('--state requires --ledger')
    with ZipFile(args.source) as source, ZipFile(args.corpus) as corpus:
        result = audit(args.stock, source, corpus, require_original_inventories=args.require_original_inventories)
        if args.ledger is not None:
            result['file_evidence'] = audit_file_evidence(args.stock, source, corpus, args.ledger, args.state,
                                                         require_contexts=args.require_original_inventories)
        print(json.dumps(result, indent=2))
